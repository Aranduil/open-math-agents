import OMAReductions.R_oeis_a389335_R2_H4_R1

/-
本文件改编自 vinnor 编写并发布的三色圈 Ramsey 数上界 Lean 证明。
https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
MIT License

Copyright (c) 2026 vinnor

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- Foundation
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- GraphBridge
section
namespace Erdos556

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycleGraph_adj_iff_next (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = next b ∨ b = next a := by
  match n with
  | 0 | 1 => omega
  | t + 2 =>
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      next_eq_add_one hn b, next_eq_add_one hn a]

variable {m : Nat}

def Coloring.colourGraph (c : Coloring m) (k : Color) : SimpleGraph (Vertex m) where
  Adj x y := x ≠ y ∧ c.color x y = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (c.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance Coloring.decidableColourGraph (c : Coloring m) (k : Color) :
    DecidableRel (c.colourGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c.color x y = k))

end Erdos556
end

-- OddRepair
section
namespace Erdos556.Repair

variable {m : Nat} {c : Coloring m} {r : Color}
variable {C X A B : List (Vertex m)} {x : Vertex m}
variable {F : List (List (Vertex m))}

def ValidChunk (c : Coloring m) (r : Color) (C A : List (Vertex m)) : Prop :=
  ∃ h : A ≠ [], A.head h ∈ C ∧ A.getLast h ∈ C ∧
    A.IsChain (fun a b => c.color a b = r)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem distinctReps (f : List (Vertex m) → Vertex m)
    (h : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A) : (F.map f).Nodup := by
  induction F with
  | nil => simp
  | cons A F ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2.1 (fun B hb => hf B (by simp [hb]))⟩
    intro he
    obtain ⟨B,hB,e⟩ := List.mem_map.mp he
    exact h.2.2 _ (hf A (by simp)) _
      (List.mem_flatten.mpr ⟨B,hB,hf B (by simp [hB])⟩) e.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem chooseChunk (f : List (Vertex m) → Vertex m)
    (hn : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A ∧ f A ∈ C)
    {N : List (Vertex m)} (nd : N.Nodup) (ns : N ⊆ C)
    (size : C.length < F.length + N.length) :
    ∃ A G, F.Perm (A :: G) ∧ f A ∈ N := by
  by_contra! h
  have dis : ∀ a ∈ F.map f, ∀ b ∈ N, a ≠ b := by
    intro a ha b hb e
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact h A _ (List.perm_cons_erase hA) (e.symm ▸ hb)
  have hd := List.nodup_append.mpr
    ⟨distinctReps f hn (fun A hA => (hf A hA).1), nd, dis⟩
  have ss : F.map f ⊆ C := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact (hf A hA).2
  have le := hd.length_le_of_subset (List.append_subset.mpr ⟨ss,ns⟩)
  simp only [List.length_append,List.length_map] at le
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mergeChunk (ha : ValidChunk c r C A) (hb : ValidChunk c r C B)
    (left : c.color x (A.getLast?.getD x) = r)
    (right : c.color x (B.head?.getD x) = r) :
    ValidChunk c r C (A ++ x :: B) := by
  obtain ⟨na,fa,_,ca⟩ := ha
  obtain ⟨nb,_,lb,cb⟩ := hb
  have nx : x :: B ≠ [] := by simp
  refine ⟨by simp,by rw [List.head_append_of_ne_nil na]; exact fa,
    by rw [List.getLast_append_of_ne_nil _ nx,List.getLast_cons nb]; exact lb,?_⟩
  refine List.isChain_append.mpr ⟨ca,List.isChain_cons.mpr ⟨?_,cb⟩,?_⟩
  · simpa [List.head?_eq_some_head nb] using right
  · simp only [List.getLast?_eq_some_getLast na,Option.getD_some] at left
    simpa [List.getLast?_eq_some_getLast na] using (c.symmetric _ x).trans left
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem insertOutsiders
    (nd : (X ++ C).Nodup)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      X.length + 1 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    ∃ F : List (List (Vertex m)), F.flatten.Perm (X ++ C) ∧
      F.length + X.length = C.length ∧ ∀ A ∈ F, ValidChunk c r C A := by
  induction X with
  | nil =>
    refine ⟨C.map (fun a => [a]),?_,by simp,?_⟩
    · have e : (C.map fun a => [a]).flatten = C := by
        clear nd near
        induction C with
        | nil => rfl
        | cons a C ih => simp [ih]
      rw [e,List.nil_append]
    · intro A hA
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
      exact ⟨by simp, by simpa, by simpa, by simp⟩
  | cons x X ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    obtain ⟨F,perm,len,valid⟩ := ih nd.2 (by
      intro z hz
      obtain ⟨N,d,s,n,col⟩ := near z (List.mem_cons_of_mem _ hz)
      exact ⟨N,d,s,by simp only [List.length_cons] at n; omega,col⟩)
    obtain ⟨N,ndN,sub,nlen,col⟩ := near x (by simp)
    rw [List.length_cons] at nlen
    have ndF := perm.symm.nodup nd.2
    obtain ⟨A,G,p,qa⟩ := chooseChunk (fun L => L.getLast?.getD x) ndF (by
      intro L hL
      obtain ⟨ne,_,last,_⟩ := valid L hL
      simpa [List.getLast?_eq_some_getLast ne] using And.intro (List.getLast_mem ne) last)
      ndN sub (by omega)
    have ndG : G.flatten.Nodup :=
      (List.nodup_append.mp (List.flatten_cons ▸ (p.flatten.nodup ndF))).2.1
    have validG : ∀ A ∈ G, ValidChunk c r C A :=
      fun D hd => valid D (p.mem_iff.mpr (List.mem_cons_of_mem _ hd))
    have lg := p.length_eq
    rw [List.length_cons] at lg
    obtain ⟨B,H,q,qb⟩ := chooseChunk (fun L => L.head?.getD x) ndG (by
      intro L hL
      obtain ⟨ne,first,_,_⟩ := validG L hL
      simpa [List.head?_eq_some_head ne] using And.intro (List.head_mem ne) first)
      ndN sub (by omega)
    have lh := q.length_eq
    rw [List.length_cons] at lh
    refine ⟨(A ++ x :: B) :: H,?_,by simp only [List.length_cons]; omega,?_⟩
    · have via := (p.trans (q.cons A)).flatten.symm.trans perm
      simp only [List.flatten_cons] at via ⊢
      rw [List.append_assoc,List.cons_append,List.cons_append]
      exact List.perm_middle.trans (via.cons x)
    · intro D hD
      rcases List.mem_cons.mp hD with e | h
      · subst D
        exact mergeChunk (valid A (p.mem_iff.mpr (by simp)))
          (validG B (q.mem_iff.mpr (by simp))) (col _ qa) (col _ qb)
      · exact validG D (q.mem_iff.mpr (List.mem_cons_of_mem _ h))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem joinChunks
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : F.flatten.Nodup) (nf : F ≠ [])
    (valid : ∀ A ∈ F, ValidChunk c r C A) :
    ValidChunk c r C F.flatten := by
  induction F with
  | nil => contradiction
  | cons A F ih =>
    have ha := valid A (by simp)
    rw [List.flatten_cons] at nd ⊢
    by_cases e : F = []
    · simpa [e] using ha
    obtain ⟨na,fa,la,ca⟩ := ha
    obtain ⟨_,ndF,dis⟩ := List.nodup_append.mp nd
    obtain ⟨nb,fb,lb,cb⟩ := ih ndF e (fun B hb => valid B (List.mem_cons_of_mem _ hb))
    refine ⟨by simp [na],by rw [List.head_append_of_ne_nil na]; exact fa,
      by rw [List.getLast_append_of_ne_nil _ nb]; exact lb,?_⟩
    refine List.isChain_append.mpr ⟨ca,cb,?_⟩
    simpa [List.getLast?_eq_some_getLast na,List.head?_eq_some_head nb] using
      clique _ la _ fb (dis _ (List.getLast_mem na) _ (List.head_mem nb))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem closeChunk
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : A.Nodup) (len : 2 ≤ A.length) (valid : ValidChunk c r C A) :
    HasMonoCycle c A.length := by
  obtain ⟨ne,first,last,chain⟩ := valid
  refine ⟨fun i => A[i.val],r,fun i j e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  change c.color A[i.val] A[(next i).val] = r
  by_cases h : i.val + 1 < A.length
  · simp only [next_val_of_lt h]
    exact List.isChain_iff_getElem.mp chain _ h
  · have hi : i.val = A.length - 1 := by omega
    have he : (next i).val = 0 := next_val_of_last (by omega)
    have memlast : A[i.val] ∈ C := by
      rw [List.getLast_eq_getElem] at last
      simpa only [hi] using last
    have memfirst : A[(next i).val] ∈ C := by
      rw [List.head_eq_getElem] at first
      simpa only [he] using first
    exact clique _ memlast _ memfirst (fun eq =>
      (next_ne_self len i) (Fin.ext ((List.getElem_inj nd).mp eq.symm)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem repairedInsertion {k d : Nat} (hk : 1 ≤ k)
    (size : C.length + d = 2*k) (count : X.length = d+1)
    (nd : (X ++ C).Nodup)
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      d + 2 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨F,p,_,v⟩ := insertOutsiders nd (c := c) (r := r) (by
    rw [count]; exact near)
  have eq : F.flatten.length = 2*k+1 := by
    rw [p.length_eq,List.length_append]
    omega
  have ne : F ≠ [] := by
    intro e
    simp [e] at eq
  have good := joinChunks clique (p.symm.nodup nd) ne v
  rw [← eq]
  exact closeChunk clique (p.symm.nodup nd) (by omega) good

end Erdos556.Repair
end

-- Alternating
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {blue : Color}
variable {a b : Nat → Vertex m} {x u : Vertex m}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem alternatingClosure (hk : 2 ≤ k)
    (ha : ∀ i j, i < k-1 → j < k-1 → a i = a j → i = j)
    (hb : ∀ i j, i < k → j < k → b i = b j → i = j)
    (hab : ∀ i j, i < k-1 → j < k → a i ≠ b j ∧ c.color (a i) (b j) = blue)
    (haout : ∀ i, i < k-1 → a i ≠ x ∧ a i ≠ u)
    (hbout : ∀ j, j < k → b j ≠ x ∧ b j ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (first : c.color u (b 0) = blue) (last : c.color (b (k-1)) x = blue) :
    HasMonoCycle c (2*k+1) := by
  let f : Nat → Vertex m := fun i =>
    if i = 2*k then u else if i = 2*k-1 then x else
    if i%2 = 0 then b (i/2) else a (i/2)
  have inj : ∀ i j, i ≤ 2*k → j ≤ 2*k → f i = f j → i = j := by
    intro i j hi hj he
    have oi : i/2 < k-1 → a (i/2) ≠ x ∧ a (i/2) ≠ u := haout _
    have oj : j/2 < k-1 → a (j/2) ≠ x ∧ a (j/2) ≠ u := haout _
    have pi := hbout (i/2)
    have pj := hbout (j/2)
    have ca := ha (i/2) (j/2)
    have cb := hb (i/2) (j/2)
    have dij := hab (i/2) (j/2)
    have dji := hab (j/2) (i/2)
    unfold f at he
    split at he <;> split at he <;> try grind
  refine ⟨fun i => f i.val, blue, fun i j h => Fin.ext (inj i j (by omega) (by omega) h), ?_⟩
  intro i
  change c.color (f i.val) (f (next i).val) = blue
  by_cases hi : i.val = 2*k
  · rw [next_val_of_last (by omega),hi]
    simpa [f,show 0 ≠ 2*k by omega,show 0 ≠ 2*k-1 by omega] using first
  rw [next_val_of_lt (by omega)]
  by_cases hx : i.val = 2*k-1
  · simpa [f,hx,show 2*k-1 ≠ 2*k by omega,show 2*k-1+1 = 2*k by omega] using cross
  by_cases hz : i.val = 2*k-2
  · simp only [f,if_neg hi,if_neg hx,if_neg (show i.val+1 ≠ 2*k by omega),
      if_pos (show i.val+1 = 2*k-1 by omega), if_pos (show i.val%2 = 0 by omega),
      show i.val/2 = k-1 by omega]
    exact last
  simp only [f, if_neg hi, if_neg hx, if_neg (show i.val+1 ≠ 2*k by omega),
    if_neg (show i.val+1 ≠ 2*k-1 by omega)]
  by_cases he : i.val%2 = 0
  · rw [if_pos he, if_neg (show (i.val+1)%2 ≠ 0 by omega),c.symmetric]
    exact (hab _ _ (by omega) (by omega)).2
  · rw [if_neg he, if_pos (show (i.val+1)%2 = 0 by omega)]
    exact (hab _ _ (by omega) (by omega)).2

def entry (L : List (Vertex m)) (fallback : Vertex m) (i : Nat) :=
  L[i]?.getD fallback
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem entry_mem {L : List (Vertex m)} {i : Nat} (h : i < L.length) :
    entry L x i ∈ L := by
  simp only [entry,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem entry_inj {L : List (Vertex m)} (hd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (he : entry L x i = entry L x j) : i = j := by
  apply (List.getElem?_inj hi hd).mp
  simp only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at he ⊢
  exact congrArg some he
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem equalityObstruction (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    {v w : Vertex m} (hv : v ∈ B) (hw : w ∈ B) (hne : v ≠ w)
    (first : c.color u v = blue) (last : c.color w x = blue) :
    HasMonoCycle c (2*k+1) := by
  have hw' : w ∈ B.erase v := (List.mem_erase_of_ne hne.symm).mpr hw
  let L := v :: (B.erase v).erase w
  have len : k-1 ≤ L.length := by
    simp only [L, List.length_cons,List.length_erase_of_mem hw',List.length_erase_of_mem hv]
    omega
  have nd : L.Nodup :=
    List.nodup_cons.mpr ⟨fun h => nb.not_mem_erase (List.mem_of_mem_erase h),
      (nb.erase v).erase w⟩
  have nw : w ∉ L := by
    simp only [L,List.mem_cons]
    exact fun h => h.elim hne.symm (nb.erase v).not_mem_erase
  let a := entry A x
  let b := fun i => if i = k-1 then w else entry L x i
  have am (i : Nat) (hi : i < k-1) : a i ∈ A := entry_mem (by omega)
  have bm (i : Nat) (hi : i < k) : b i ∈ B := by
    unfold b
    split
    · exact hw
    · have he : entry L x i ∈ L := entry_mem (by omega)
      rcases List.mem_cons.mp he with h|h
      · exact h ▸ hv
      · exact List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have binj (i j : Nat) (hi : i < k) (hj : j < k) (e : b i = b j) : i = j := by
    unfold b at e
    split at e <;> split at e
    · omega
    · exact False.elim (nw (e.symm ▸ (entry_mem (x := x) (L := L) (i := j) (by omega))))
    · exact False.elim (nw (e ▸ (entry_mem (x := x) (L := L) (i := i) (by omega))))
    · exact entry_inj nd (by omega) (by omega) e
  refine alternatingClosure (a := a) (b := b) hk ?_ binj
    (fun i j hi hj => join _ (am i hi) _ (bm j hj))
    (fun i hi => ao _ (am i hi)) (fun i hi => bo _ (bm i hi)) hxu cross ?_ ?_
  · intro i j hi hj e
    exact entry_inj na (by omega) (by omega) e
  · simpa [b, show 0 ≠ k-1 by omega, entry,L] using first
  · simpa [b] using last
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem repairedJoin (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (hu : ∃ v ∈ B, c.color u v = blue)
    (hx : ∃ w ∈ B, ∃ z ∈ B, w ≠ z ∧ c.color x w = blue ∧ c.color x z = blue) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨v,hv,h1⟩ := hu
  obtain ⟨w,hw,z,hz,hwz,h2,h3⟩ := hx
  by_cases he : v = w
  · subst v
    exact equalityObstruction hk na nb sa sb join ao bo hxu cross hw hz hwz h1
      ((c.symmetric z x).trans h3)
  · exact equalityObstruction hk na nb sa sb join ao bo hxu cross hv hw he h1
      ((c.symmetric w x).trans h2)

end Erdos556.Repair
end

-- RepairArithmetic
section
namespace Erdos556.Repair
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem contactContradiction {k b m t g h σ : Nat}
    (_hk : 4 ≤ k) (total : m + t + b = 8 * k + 1)
    (hm : m ≤ 4 * k) (ht : t ≤ 4 * k)
    (small : b < (3 * k - σ) / 2) (cap : g + h ≤ k + σ)
    (left : 3 * k + 2 ≤ m → 2 * k ≤ g + 2 * (4 * k - m) + 1)
    (right : 3 * k + 2 ≤ t → 2 * k ≤ h + 2 * (4 * k - t) + 1) : False := by
  have budget : 2 * b + σ + 2 ≤ 3 * k := by omega
  by_cases lm : 3 * k + 2 ≤ m
  · have l := left lm
    by_cases rt : 3 * k + 2 ≤ t
    · have r := right rt
      omega
    · omega
  · have r := right (by omega)
    omega

end Erdos556.Repair
end

-- OddFamilies
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {g r b : Color}
variable {A B S X : List (Vertex m)} {x u : Vertex m}

def contacts (c : Coloring m) (x : Vertex m) (r : Color) (A : List (Vertex m)) : Nat :=
  A.countP (fun a => decide (c.color x a = r))

def Clique (c : Coloring m) (r : Color) (A : List (Vertex m)) : Prop :=
  ∀ a ∈ A, ∀ z ∈ A, a ≠ z → c.color a z = r
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cliqueCycle (cl : Clique c r A) (nd : A.Nodup)
    {n : Nat} (hn : 2 ≤ n) (sn : n ≤ A.length) : HasMonoCycle c n := by
  refine ⟨fun i => A[i.val]'(by omega),r,
    fun _ _ e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  exact cl _ (List.getElem_mem _) _ (List.getElem_mem _)
    (fun e => next_ne_self hn i (Fin.ext ((List.getElem_inj nd).mp e.symm)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem twoContacts (nd : A.Nodup) (h : 2 ≤ contacts c x b A) :
    ∃ w ∈ A, ∃ z ∈ A, w ≠ z ∧ c.color x w = b ∧ c.color x z = b := by
  unfold contacts at h
  rw [List.countP_eq_length_filter] at h
  let p := fun a => decide (c.color x a = b)
  have aux : ∀ L : List (Vertex m), L.Nodup → 2 ≤ L.length →
      ∃ w ∈ L, ∃ z ∈ L, w ≠ z := by
    intro L d n
    refine ⟨L[0],List.getElem_mem _,L[1],List.getElem_mem _,?_⟩
    exact fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e)
  obtain ⟨w,hw,z,hz,ne⟩ := aux _ (nd.filter p) h
  rw [List.mem_filter] at hw hz
  exact ⟨w,hw.1,z,hz.1,ne,of_decide_eq_true hw.2,of_decide_eq_true hz.2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bothBlue (hk : 2 ≤ k)
    (na : A.Nodup) (nb : B.Nodup) (sa : k ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = b)
    (xa : x ∉ A) (xb : x ∉ B)
    (ha : ∃ a ∈ A, c.color x a = b)
    (hb : ∃ y ∈ B, c.color x y = b) : HasMonoCycle c (2*k+1) := by
  obtain ⟨a,ma,ea⟩ := ha
  obtain ⟨y,my,ey⟩ := hb
  obtain ⟨z,mz,nz⟩ : ∃ z ∈ B, z ≠ y := by
    by_contra! bad
    have sub : B ⊆ [y] := by intro z hz; simp [bad z hz]
    have h := nb.length_le_of_subset sub
    simp at h
    omega
  refine equalityObstruction (x := x) (u := a) hk (na.erase a) nb ?_ sb
    (fun i hi j hj => join i (List.mem_of_mem_erase hi) j hj) ?_ ?_
    (fun e => xa (e.symm ▸ ma)) ea mz my nz (join a ma z mz).2
    ((c.symmetric y x).trans ey)
  · rw [List.length_erase_of_mem ma]; omega
  · intro i hi
    exact ⟨fun e => xa (e ▸ List.mem_of_mem_erase hi),
      fun e => na.not_mem_erase (e ▸ hi)⟩
  · intro j hj
    exact ⟨fun e => xb (e ▸ hj),(join a ma j hj).1.symm⟩

structure Restored (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) where
  red : Color
  blue : Color
  palette : ∀ e : Color, e = red ∨ e = blue ∨ e = g
  u : Vertex m
  A : List (Vertex m)
  B : List (Vertex m)
  order : S.Perm (u :: (A ++ B))
  nd : S.Nodup
  bigA : k ≤ A.length
  bigB : k ≤ B.length
  smallA : (u :: A).length ≤ 2*k
  smallB : B.length ≤ 2*k
  clA : Clique c red (u :: A)
  clB : Clique c red B
  join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue
  side : ∀ j ∈ B, c.color u j = red ∨ c.color u j = blue
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem contactsBound (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g) :
    A.length ≤ contacts c x r A + contacts c x b A + contacts c x g A := by
  unfold contacts
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    rcases palette (c.color x a) with h|h|h <;> rw [if_pos h] <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem contactZero (h : ¬ ∃ y ∈ A, c.color x y = b) :
    contacts c x b A = 0 := by
  apply List.countP_eq_zero.mpr
  exact fun y hy e => h ⟨y,hy,of_decide_eq_true e⟩

def Eligible (c : Coloring m) (r : Color) (k : Nat)
    (C : List (Vertex m)) (x : Vertex m) : Prop :=
  2*k - C.length + 2 ≤ contacts c x r C

def Restored.assignable (T : Restored c g k S) (x : Vertex m) : Prop :=
  Eligible c T.red k (T.u :: T.A) x ∨ Eligible c T.red k T.B x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Restored.localFloor (T : Restored c g k S) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (out : x ∉ S)
    (miss : ¬ T.assignable x) :
    2*k ≤ contacts c x g S + 2*(4*k-S.length) + 1 := by
  have nd := T.order.nodup T.nd
  rw [List.nodup_cons,List.nodup_append] at nd
  have na := nd.2.1
  have nb := nd.2.2.1
  have ho : x ∉ T.u :: (T.A ++ T.B) := fun h => out (T.order.mem_iff.mpr h)
  simp only [List.mem_cons,List.mem_append,not_or] at ho
  have leA := T.smallA
  rw [List.length_cons] at leA
  have leB := T.smallB
  have len := T.order.length_eq
  rw [List.length_cons,List.length_append] at len
  have cA := contactsBound (A := T.A) (c := c) (x := x) T.palette
  have cB := contactsBound (A := T.B) (c := c) (x := x) T.palette
  have hredA : contacts c x T.red T.A + (if c.color x T.u = T.red then 1 else 0)
      ≤ 2*k - (T.A.length+1) + 1 := by
    have h : ¬ Eligible c T.red k (T.u :: T.A) x := fun e => miss (.inl e)
    simp only [Eligible,List.length_cons,contacts,List.countP_cons,decide_eq_true_eq] at h
    unfold contacts
    omega
  have hredB : contacts c x T.red T.B ≤ 2*k - T.B.length + 1 := by
    have h : ¬ Eligible c T.red k T.B x := fun e => miss (.inr e)
    unfold Eligible at h
    omega
  have gr : contacts c x g S = contacts c x g T.A + contacts c x g T.B +
      (if c.color x T.u = g then 1 else 0) := by
    unfold contacts
    rw [T.order.countP_eq,List.countP_cons,List.countP_append]
    simp only [decide_eq_true_eq]
  by_cases hb : ∃ y ∈ T.B, c.color x y = T.blue
  · have ha : ¬ ∃ a ∈ T.A, c.color x a = T.blue :=
      fun h => avoid (bothBlue hk na nb T.bigA T.bigB T.join ho.2.1 ho.2.2 h hb)
    have zero := contactZero ha
    by_contra bad
    have full : T.B.length = 2*k := by omega
    have xu : c.color x T.u = T.blue := by
      rcases T.palette (c.color x T.u) with e|e|e
      · rw [if_pos e] at hredA; omega
      · exact e
      · rw [if_pos e] at gr; omega
    have ub : ∃ y ∈ T.B, c.color T.u y = T.blue := by
      by_contra! h
      have red : ∀ y ∈ T.B, c.color T.u y = T.red :=
        fun y hy => (T.side y hy).resolve_right (h y hy)
      have cl : Clique c T.red (T.u :: T.B) := by
        intro a ha z hz ne
        rcases List.mem_cons.mp ha with rfl|ha <;>
          rcases List.mem_cons.mp hz with rfl|hz
        · exact absurd rfl ne
        · exact red z hz
        · rw [c.symmetric]; exact red a ha
        · exact T.clB a ha z hz ne
      have d : (T.u :: T.B).Nodup :=
        List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_append_right _ h),nb⟩
      exact avoid (cliqueCycle cl d (by omega) (by simp [full]))
    have xb := twoContacts (c := c) (b := T.blue) (x := x) nb (by omega)
    have outs : ∀ z ∈ T.A ++ T.B, z ≠ x ∧ z ≠ T.u := by
      intro z hz
      exact ⟨fun e => out (T.order.mem_iff.mpr (List.mem_cons_of_mem _ (e ▸ hz))),
        fun e => nd.1 (e ▸ hz)⟩
    exact avoid (repairedJoin hk na nb (by have := T.bigA; omega) T.bigB T.join
      (fun i hi => outs i (List.mem_append_left _ hi))
      (fun j hj => outs j (List.mem_append_right _ hj)) ho.1 xu ub xb)
  · have zero := contactZero hb
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem eligibleCapacity (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (size : A.length ≤ 2*k) (cl : Clique c r A)
    (nd : (X ++ A).Nodup) :
    X.countP (fun x => decide (2*k - A.length + 2 ≤ contacts c x r A)) ≤
      2*k - A.length := by
  let d := 2*k - A.length
  let p := fun x => decide (d + 2 ≤ contacts c x r A)
  change X.countP p ≤ d
  rw [List.countP_eq_length_filter]
  by_contra! h
  let Y := (X.filter p).take (d+1)
  have sub : ∀ y ∈ Y, y ∈ X ∧ p y = true :=
    fun _ hy => List.mem_filter.mp (List.mem_of_mem_take hy)
  obtain ⟨nx,na,dis⟩ := List.nodup_append.mp nd
  have dy : (Y ++ A).Nodup :=
    List.nodup_append.mpr ⟨(nx.filter p).sublist (List.take_sublist _ _),na,
      fun a ha => dis a (sub a ha).1⟩
  refine avoid (repairedInsertion (d := d) hk (by unfold d; omega)
    (by simp only [Y,List.length_take]; omega) dy cl ?_)
  intro x hx
  let q := fun y => decide (c.color x y = r)
  refine ⟨A.filter q,na.filter q,fun _ h => (List.mem_filter.mp h).1,?_,
    fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2⟩
  have hr : d+2 ≤ contacts c x r A := of_decide_eq_true (sub x hx).2
  rwa [contacts,List.countP_eq_length_filter] at hr
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem countCover (p q s : Vertex m → Bool)
    (h : ∀ x ∈ X, p x = true → q x = true ∨ s x = true) :
    X.countP p ≤ X.countP q + X.countP s := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.countP_cons]
    split
    · rcases hx (by assumption) with e|e <;> rw [if_pos e] <;> omega
    · omega

def demand (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m))
    (x : Vertex m) : Bool :=
  decide (3*k + 2 ≤ S.length ∧ contacts c x g S + 2*(4*k-S.length) + 1 < 2*k)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sideCapacity (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : (X ++ S).Nodup)
    (structureOn : 3*k+2 ≤ S.length → Nonempty (Restored c g k S)) :
    X.countP (demand c g k S) ≤ 4*k - S.length := by
  by_cases h : 3*k+2 ≤ S.length
  · obtain ⟨T⟩ := structureOn h
    obtain ⟨nx,_,dis⟩ := List.nodup_append.mp nd
    have out : ∀ x ∈ X, x ∉ S := fun x hx hs => dis x hx x hs rfl
    have nd' : (X ++ (T.u :: T.A) ++ T.B).Nodup := by
      rw [List.append_assoc,List.cons_append]
      exact ((List.Perm.refl X).append T.order).nodup nd
    obtain ⟨da,db,disb⟩ := List.nodup_append.mp nd'
    have dxb := List.nodup_append.mpr
      ⟨nx,db,fun x hx => disb x (List.mem_append_left _ hx)⟩
    have ca := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallA T.clA da
    have cb := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallB T.clB dxb
    have cover := countCover (X := X) (demand c g k S)
      (fun x => decide (2*k-(T.u :: T.A).length+2 ≤ contacts c x T.red (T.u :: T.A)))
      (fun x => decide (2*k-T.B.length+2 ≤ contacts c x T.red T.B)) (by
        intro x hx e
        have lt := (of_decide_eq_true e).2
        have yes : T.assignable x := by
          by_contra no
          exact Nat.not_lt_of_ge (T.localFloor hk avoid (out x hx) no) lt
        simpa only [decide_eq_true_eq, Restored.assignable, Eligible] using yes)
    have len := T.order.length_eq
    rw [List.length_cons,List.length_append] at len
    have sa := T.smallA
    have sb := T.smallB
    have la : (T.u :: T.A).length = T.A.length + 1 := rfl
    omega
  · have z : X.countP (demand c g k S) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun x _ e => h (of_decide_eq_true e).1
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem assignmentFloor {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (order : A.length + B.length + X.length = 8*k+1)
    (sa : A.length ≤ 4*k) (sb : B.length ≤ 4*k)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (left : 3*k+2 ≤ A.length → Nonempty (Restored c g k A))
    (right : 3*k+2 ≤ B.length → Nonempty (Restored c g k B))
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  by_contra! bad
  have cover := countCover (X := X) (fun _ => true) (demand c g k A) (demand c g k B)
    (by
      intro x hx _
      by_contra! no
      simp only [demand, ne_eq, decide_eq_true_eq,not_and,not_lt] at no
      exact contactContradiction hk order sa sb bad (cap x hx) no.1 no.2)
  rw [List.countP_true] at cover
  have ca := sideCapacity (by omega : 2 ≤ k) avoid na left
  have cb := sideCapacity (by omega : 2 ≤ k) avoid nb right
  omega

def SideSplit (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
    Clique c r A ∧ Clique c r B ∧ ∀ i ∈ A, ∀ j ∈ B, c.color i j = b

def Free (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, a ≠ z → c.color a z ≠ g

def SideLaw (c : Coloring m) (g : Color) (k : Nat) : Prop :=
  ∀ S : List (Vertex m), S.Nodup → Free c g S →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 → SideSplit c g S
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cliqueBound (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : A.Nodup) (cl : Clique c r A) : A.length ≤ 2*k := by
  by_contra! h
  exact avoid (cliqueCycle cl nd (by omega) h)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem putBack (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S)
    (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (p : S.Perm (u :: (A ++ B)))
    (ca : Clique c r A) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b)
    (ba : k ≤ A.length) (bb : k ≤ B.length)
    (miss : ¬ ∃ a ∈ A, c.color u a = b) :
    Nonempty (Restored c g k S) := by
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have ru : ∀ z ∈ A ++ B, c.color u z = r ∨ c.color u z = b := by
    intro z hz
    rcases palette (c.color u z) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact False.elim (free u (p.mem_iff.mpr (by simp)) z
        (p.mem_iff.mpr (List.mem_cons_of_mem _ hz)) (fun e => d.1 (e.symm ▸ hz)) h)
  have red : ∀ z ∈ A, c.color u z = r := by
    intro z hz
    exact (ru z (List.mem_append_left _ hz)).resolve_right (fun e => miss ⟨z,hz,e⟩)
  have cc : Clique c r (u :: A) := by
    intro a ha z hz ne
    rcases List.mem_cons.mp ha with rfl|ha1 <;> rcases List.mem_cons.mp hz with rfl|hz1
    · exact absurd rfl ne
    · exact red z hz1
    · rw [c.symmetric]; exact red a ha1
    · exact ca a ha1 z hz1 ne
  have dn := List.nodup_cons.mpr
    ⟨show u ∉ A from fun h => d.1 (List.mem_append_left _ h),d.2.1⟩
  exact ⟨⟨r,b,palette,u,A,B,p,nd,ba,bb,
    cliqueBound (by omega) avoid dn cc,cliqueBound (by omega) avoid d.2.2.1 cb,
    cc,cb,(fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩),
    fun j hj => ru j (List.mem_append_right _ hj)⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem restoreSide (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (split : SideSplit c g S) :
    Nonempty (Restored c g k S) := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,p,ca,cb,join⟩ := split
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have a := cliqueBound (by omega) avoid d.2.1 ca
  have t := cliqueBound (by omega) avoid d.2.2.1 cb
  have len := p.length_eq
  rw [List.length_cons,List.length_append] at len
  by_cases h : ∃ z ∈ A, c.color u z = b
  · have miss : ¬ ∃ z ∈ B, c.color u z = b := by
      intro h'
      exact avoid (bothBlue hk d.2.1 d.2.2.1 (by omega) (by omega)
        (fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩)
        (fun hh => d.1 (List.mem_append_left _ hh))
        (fun hh => d.1 (List.mem_append_right _ hh)) h h')
    exact putBack hk avoid nd free palette (p.trans (List.perm_append_comm.cons u)) cb ca
      (fun i hi j hj => (c.symmetric i j).trans (join j hj i hi)) (by omega) (by omega) miss
  · exact putBack hk avoid nd free palette p ca cb join (by omega) (by omega) h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sideBound (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (law : SideLaw c g k) (nd : S.Nodup) (free : Free c g S) :
    S.length ≤ 4*k ∧ (3*k+2 ≤ S.length → Nonempty (Restored c g k S)) := by
  have size : S.length ≤ 4*k := by
    by_contra! bad
    let V := S.take (4*k+1)
    have len : V.length = 4*k+1 := by simp only [V,List.length_take]; omega
    have d : V.Nodup := nd.sublist (List.take_sublist _ _)
    have f : Free c g V :=
      fun a ha z hz => free a (List.mem_of_mem_take ha) z (List.mem_of_mem_take hz)
    obtain ⟨T⟩ := restoreSide hk avoid d f (by omega) (law V d f (by omega) (by omega))
    have ha := T.smallA
    have hb := T.smallB
    have le := T.order.length_eq
    rw [List.length_cons] at ha
    rw [List.length_cons,List.length_append] at le
    omega
  exact ⟨size,fun h => restoreSide hk avoid nd free h (law S nd free h (by omega))⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem correctedAssignment {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (law : SideLaw c g k)
    (order : A.length + B.length + X.length = 8*k+1)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (fa : Free c g A) (fb : Free c g B)
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  obtain ⟨sa,a⟩ := sideBound (by omega) avoid law (List.nodup_append.mp na).2.1 fa
  obtain ⟨sb,b⟩ := sideBound (by omega) avoid law (List.nodup_append.mp nb).2.1 fb
  exact assignmentFloor hk avoid order sa sb na nb a b cap

end Erdos556.Repair
end

-- OddSide
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {r b g : Color}
variable {S A B V W : List (Vertex m)} {u x y z t : Vertex m}

def Seed (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ (u :: (A ++ B)).Nodup ∧ (u :: (A ++ B)) ⊆ S ∧
    A.length = k ∧ B.length = k+1 ∧ Clique c r (u :: A) ∧ Clique c r B ∧
    ∀ i ∈ A, ∀ j ∈ B, c.color i j = b

def Sees (c : Coloring m) (r : Color) (V A : List (Vertex m)) : Prop :=
  ∀ x ∈ V, ∀ a ∈ A, x ≠ a → c.color x a = r
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem lengthErase (A : List (Vertex m)) (x : Vertex m) :
    A.length ≤ (A.erase x).length + 1 := by
  by_cases h : x ∈ A
  · rw [List.length_erase_of_mem h]; omega
  · simp [List.erase_of_not_mem h]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem corePath {q : Nat}
    (lo : 3 ≤ q) (hi : q ≤ A.length) (nd : A.Nodup) (sub : A ⊆ V)
    (sees : Sees c r V A) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) :
    ∃ P : List (Vertex m), P.Nodup ∧ P ⊆ V ∧ P.length = q ∧
      P.head? = some x ∧ P.getLast? = some y ∧
      P.IsChain (fun a z => c.color a z = r) := by
  let L := ((A.erase x).erase y).take (q-2)
  have len : L.length = q-2 := by
    have h1 := lengthErase A x
    have h2 := lengthErase (A.erase x) y
    simp only [L,List.length_take]
    omega
  have d : L.Nodup := ((nd.erase x).erase y).sublist (List.take_sublist _ _)
  have sm : L ⊆ A :=
    fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have nx : x ∉ L :=
    fun h => nd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have ny : y ∉ L :=
    fun h => (nd.erase x).not_mem_erase (List.mem_of_mem_take h)
  have dl := List.nodup_cons.mpr ⟨nx,d⟩
  have df : ((x :: L) ++ [y]).Nodup := by
    refine List.nodup_append.mpr ⟨dl,by simp,?_⟩
    intro a ha z hz
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ne
    · exact fun e => ny (e ▸ ha)
  have sl : x :: L ⊆ V := by
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun e => e ▸ hx) (fun h => sub (sm h))
  have path : (x :: L).IsChain (fun a z => c.color a z = r) := by
    apply List.Pairwise.isChain
    rw [List.pairwise_cons]
    exact ⟨fun a ha => sees x hx a (sm ha) (fun e => nx (e.symm ▸ ha)),
      d.pairwise_of_forall_ne (fun a ha z hz => sees a (sub (sm ha)) z (sm hz))⟩
  refine ⟨(x :: L) ++ [y],df,List.append_subset.mpr ⟨sl,by simpa⟩,
    by simp only [List.length_append,List.length_cons,List.length_nil]; omega,
    by simp,List.getLast?_concat, List.isChain_append.mpr ⟨path,by simp,?_⟩⟩
  have nl : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ml := List.getLast_mem nl
  have e := (c.symmetric (L.getLast nl) y).trans
    (sees y hy _ (sm ml) (fun h => ny (h.symm ▸ ml)))
  simpa [List.getLast?_eq_some_getLast (show x :: L ≠ [] by simp),List.getLast_cons nl]
    using e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem independentCrossings (hk : 3 ≤ k)
    (da : A.Nodup) (db : B.Nodup)
    (sa : k ≤ A.length) (sb : k+1 ≤ B.length)
    (va : A ⊆ V) (wb : B ⊆ W) (sep : ∀ i ∈ V, ∀ j ∈ W, i ≠ j)
    (ra : Sees c r V A) (rb : Sees c r W B)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ W) (ht : t ∈ W)
    (ne : x ≠ y) (ne' : z ≠ t)
    (xz : c.color x z = r) (yt : c.color y t = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨P,dp,pv,lp,hp,tp,cp⟩ := corePath hk sa da va ra hx hy ne
  obtain ⟨Q,dq,qw,lq,hq,tq,cq⟩ := corePath (by omega) sb db wb rb ht hz ne'.symm
  have nd := List.nodup_append.mpr
    ⟨dp,dq,fun i hi j hj => sep i (pv hi) j (qw hj)⟩
  have len : (P ++ Q).length = 2*k+1 := by rw [List.length_append,lp,lq]; omega
  have chain : (P ++ Q).IsChain (fun a z => c.color a z = r) :=
    List.isChain_append.mpr ⟨cp,cq,by simpa [tp,hq] using yt⟩
  have pn : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have qn : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have cl : Clique c r [x,z] := by
    intro a ha u hu h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hu
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · contradiction
    · exact xz
    · exact (c.symmetric _ _).trans xz
    · contradiction
  rw [List.head?_eq_some_head pn,Option.some.injEq] at hp
  rw [List.getLast?_eq_some_getLast qn,Option.some.injEq] at tq
  rw [←len]
  exact closeChunk cl nd (by omega)
    ⟨by simp [pn],by rw [List.head_append_of_ne_nil pn,hp]; simp,
      by rw [List.getLast_append_of_ne_nil _ qn,tq]; simp,chain⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem growParts (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (unlike : r ≠ b)
    (nd : (u :: (A ++ B)).Nodup) (sub : (u :: (A ++ B)) ⊆ S)
    (sa : A.length = k) (sb : B.length = k+1)
    (ca : Clique c r (u :: A)) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b) :
    ∃ V W : List (Vertex m), S.Perm (V ++ W) ∧ A ⊆ V ∧ B ⊆ W ∧
      k+1 ≤ V.length ∧ k+1 ≤ W.length ∧ Sees c r V A ∧ Sees c r W B := by
  classical
  have da : (u :: A).Nodup := by
    rw [← List.cons_append,List.nodup_append] at nd
    exact nd.1
  rw [List.nodup_cons,List.nodup_append] at nd
  let blueA := fun x => ∃ a ∈ A, x ≠ a ∧ c.color x a = b
  let p := fun x => decide (¬blueA x)
  let V := S.filter p
  let W := S.filter (fun x => !p x)
  have v (x) : x ∈ V ↔ x ∈ S ∧ ¬blueA x := by simp [V,p]
  have w (x) : x ∈ W ↔ x ∈ S ∧ blueA x := by simp [W,p]
  have va : u :: A ⊆ V := by
    intro x hx
    refine (v x).mpr ⟨sub ?_,?_⟩
    · rw [← List.cons_append]; exact List.mem_append_left _ hx
    · rintro ⟨a,ha,ne,blue⟩
      exact unlike ((ca _ hx _ (List.mem_cons_of_mem _ ha) ne).symm.trans blue)
  have wb : B ⊆ W := by
    intro x hx
    have pos : 0 < A.length := by omega
    have h0 := List.getElem_mem pos
    refine (w x).mpr ⟨sub (List.mem_cons_of_mem _ (List.mem_append_right _ hx)),?_⟩
    exact ⟨_,h0,(nd.2.2.2 _ h0 _ hx).symm,(c.symmetric _ _).trans (join _ h0 _ hx)⟩
  have aV : A ⊆ V := fun _ h => va (List.mem_cons_of_mem _ h)
  have lv := da.length_le_of_subset va
  have lw := nd.2.2.1.length_le_of_subset wb
  rw [List.length_cons] at lv
  refine ⟨V,W,(List.filter_append_perm p S).symm,aV,wb,by omega,by omega,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨si,miss⟩ := (v i).mp hi
    rcases palette (c.color i j) with h|h|h
    · exact h
    · exact False.elim (miss ⟨j,hj,ne,h⟩)
    · exact False.elim (free _ si _ ((v _).mp (aV hj)).1 ne h)
  · intro i hi j hj ne
    obtain ⟨si,blue⟩ := (w i).mp hi
    by_cases ib : i ∈ B
    · exact cb _ ib _ hj ne
    have ia : i ∉ A := fun h => ((v _).mp (aV h)).2 blue
    rcases palette (c.color i j) with h|h|h
    · exact h
    · obtain ⟨a,ha,_,e⟩ := blue
      exact False.elim (avoid (bothBlue hk nd.2.1 nd.2.2.1 (by omega) (by omega)
        (fun s hs t ht => ⟨nd.2.2.2 _ hs _ ht,join _ hs _ ht⟩)
        ia ib ⟨a,ha,e⟩ ⟨j,hj,h⟩))
    · exact False.elim (free _ si _ ((w _).mp (wb hj)).1 ne h)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem crossingStar (pos : 0 < V.length)
    (meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t) :
    (∃ u ∈ V, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) ∨
    (∃ u ∈ W, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → j = u) := by
  by_cases e : ∃ x ∈ V, ∃ z ∈ W, c.color x z = r
  · obtain ⟨x,hx,z,hz,xz⟩ := e
    by_cases h : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = x
    · exact .inl ⟨x,hx,h⟩
    push Not at h
    obtain ⟨y,hy,t,ht,yt,ne⟩ := h
    have tz := (meet y hy x hx t ht z hz yt xz).resolve_left ne
    subst t
    refine .inr ⟨z,hz,?_⟩
    intro i hi j hj ij
    rcases meet i hi x hx j hj z hz ij xz with e|e
    · subst i
      exact (meet x hx y hy j hj z hz ij yt).resolve_left ne.symm
    · exact e
  · exact .inl ⟨V[0],List.getElem_mem pos,
      fun i hi j hj h => False.elim (e ⟨i,hi,j,hj,h⟩)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem completeJoinClique (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g V) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (nd : (V ++ W).Nodup) (lv : k+1 ≤ V.length) (lw : k ≤ W.length)
    (cross : ∀ i ∈ V, ∀ j ∈ W, c.color i j = b) :
    Clique c r V := by
  obtain ⟨dv,dw,sep⟩ := List.nodup_append.mp nd
  intro x hx y hy ne
  rcases palette (c.color x y) with h|h|h
  · exact h
  · let L := (V.erase x).erase y
    have d : L.Nodup := (dv.erase x).erase y
    have sub : L ⊆ V := fun _ hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)
    have len : k-1 ≤ L.length := by
      have h1 := lengthErase V x
      have h2 := lengthErase (V.erase x) y
      unfold L
      omega
    have h0 : 0 < W.length := by omega
    have h1 : 1 < W.length := by omega
    have m0 := List.getElem_mem h0
    have m1 := List.getElem_mem h1
    have neq : W[0] ≠ W[1] := fun e => Nat.zero_ne_one ((List.getElem_inj dw).mp e)
    refine False.elim (avoid (equalityObstruction hk d dw len lw
      (fun i hi j hj => ⟨sep i (sub hi) j hj,cross _ (sub hi) _ hj⟩) ?_
      (fun j hj => ⟨(sep _ hx _ hj).symm,(sep _ hy _ hj).symm⟩)
      ne h m0 m1 neq (cross _ hy _ m0) ((c.symmetric _ _).trans (cross _ hx _ m1))))
    intro i hi
    exact ⟨fun e => dv.not_mem_erase (List.mem_of_mem_erase (e ▸ hi)),
      fun e => (dv.erase x).not_mem_erase (e ▸ hi)⟩
  · exact False.elim (free _ hx _ hy ne h)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem removeCenter (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (nd : S.Nodup) (size : 3*k+2 ≤ S.length) (p : S.Perm (V ++ W))
    (lv : k+1 ≤ V.length) (lw : k+1 ≤ W.length)
    (hu : u ∈ V) (star : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) :
    SideSplit c g S := by
  let U := V.erase u
  have order : S.Perm (u :: (U ++ W)) := p.trans ((List.perm_cons_erase hu).append_right W)
  have duw := (List.nodup_cons.mp (order.nodup nd)).2
  have ndv := (List.nodup_append.mp (p.nodup nd)).1
  have sep := (List.nodup_append.mp duw).2.2
  have us : U ⊆ S := fun _ h => order.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have ws : W ⊆ S := fun _ h => p.mem_iff.mpr (List.mem_append_right _ h)
  have cross : ∀ i ∈ U, ∀ j ∈ W, c.color i j = b := by
    intro i hi j hj
    rcases palette (c.color i j) with h|h|h
    · have e := star i (List.mem_of_mem_erase hi) j hj h
      exact False.elim (ndv.not_mem_erase (e ▸ hi))
    · exact h
    · exact False.elim (free _ (us hi) _ (ws hj) (sep _ hi _ hj) h)
  have lu : k ≤ U.length := by unfold U; rw [List.length_erase_of_mem hu]; omega
  have clw := completeJoinClique hk avoid
    (fun i hi j hj => free i (ws hi) j (ws hj)) palette
    (List.perm_append_comm.nodup duw) lw lu
    (fun j hj i hi => (c.symmetric _ _).trans (cross _ hi _ hj))
  have bound : W.length ≤ 2*k := by
    by_contra! h
    exact avoid (cliqueCycle clw (List.nodup_append.mp duw).2.1 (by omega) h)
  have len := order.length_eq
  rw [List.length_cons,List.length_append] at len
  have clu := completeJoinClique hk avoid
    (fun i hi j hj => free i (us hi) j (us hj)) palette duw (by omega) (by omega) cross
  exact ⟨r,b,u,U,W,rg,bg,rb,order,clu,clw,cross⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem expandSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (seed : Seed c g k S) : SideSplit c g S := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,d,sub,sa,sb,ca,cb,join⟩ := seed
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  obtain ⟨V,W,p,va,wb,lv,lw,ra,rw⟩ :=
    growParts (by omega : 2 ≤ k) avoid free palette rb d sub sa sb ca cb join
  have sep := (List.nodup_append.mp (p.nodup nd)).2.2
  rw [List.nodup_cons,List.nodup_append] at d
  have meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t := by
    intro x hx y hy z hz t ht xz yt
    by_contra! bad
    exact avoid (independentCrossings hk d.2.1 d.2.2.1
      (by omega) (by omega) va wb sep ra rw hx hy hz ht bad.1 bad.2 xz yt)
  rcases crossingStar (by omega) meet with ⟨v,hv,h⟩|⟨v,hv,h⟩
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size p lv lw hv h
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size
      (p.trans List.perm_append_comm) lw lv hv
      (fun i hi j hj e => h j hj i hi ((c.symmetric _ _).trans e))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sideLawOfSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (h : ∀ S : List (Vertex m), S.Nodup → Free c g S →
      3*k+2 ≤ S.length → S.length ≤ 4*k+1 → Seed c g k S) :
    SideLaw c g k :=
  fun S nd free size bound => expandSeed hk avoid nd free size (h S nd free size bound)

end Erdos556.Repair
end

-- OddParitySeed
section
namespace Erdos556.Repair

variable {m k d : Nat} {c : Coloring m} {b r g : Color} {f : Nat → Vertex m}
variable {S A B : List (Vertex m)}

structure EvenRing (c : Coloring m) (b : Color) (k : Nat)
    (f : Nat → Vertex m) : Prop where
  inj : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → f i = f j → i = j
  step : ∀ i, i ≤ 2*k → c.color (f i) (f (i+1)) = b
  wrap : c.color (f (2*k+1)) (f 0) = b

namespace EvenRing
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem shorten (h : EvenRing c b k f)
    (p : Nat → Nat) (hp : ∀ i, i ≤ 2*k → p i ≤ 2*k+1)
    (hin : ∀ i j, i ≤ 2*k → j ≤ 2*k → p i = p j → i = j)
    (step : ∀ i, i < 2*k → c.color (f (p i)) (f (p (i+1))) = r)
    (wrap : c.color (f (p (2*k))) (f (p 0)) = r) : HasMonoCycle c (2*k+1) := by
  refine ⟨fun i => f (p i.val),r,fun i j e =>
    Fin.ext (hin i j (by omega) (by omega)
      (h.inj _ _ (hp i (by omega)) (hp j (by omega)) e)),?_⟩
  intro i
  change c.color (f (p i.val)) (f (p (next i).val)) = r
  by_cases t : i.val < 2*k
  · rw [next_val_of_lt (by omega)]
    exact step _ t
  · rw [next_val_of_last (by omega),show i.val = 2*k by omega]
    exact wrap
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem forcedChord (h : EvenRing c b k f)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (lo : 2 ≤ d) (hi : d ≤ 2*k)
    (edge : c.color (f 0) (f d) = b) :
    c.color (f 2) (f (d+1)) ≠ b := by
  intro bad
  let p := fun i : Nat => if i+1 < d then i+2 else
    if i+1 = d then 0 else 2*k+1+d-i
  apply avoid
  refine h.shorten (r := b) p ?_ ?_ ?_ ?_
  · intro i hi
    unfold p
    split_ifs <;> omega
  · intro i j hi hj he
    unfold p at he
    split_ifs at he <;> omega
  · intro i hi'
    by_cases a : i+2 < d
    · simp only [p,if_pos a,if_pos (show i+1 < d by omega)]
      exact h.step (i+2) (by omega)
    by_cases q : i+2 = d
    · simp only [p,if_pos (show i+1 < d by omega),if_neg a,q]
      exact (c.symmetric _ _).trans edge
    by_cases e : i+1 = d
    · simp only [p,if_neg (show ¬ i+1 < d by omega),if_pos e,if_neg a,if_neg q,
        show 2*k+1+d-(i+1) = 2*k+1 by omega]
      exact (c.symmetric _ _).trans h.wrap
    simp only [p,if_neg (show ¬ i+1 < d by omega),if_neg e,if_neg a,if_neg q]
    rw [c.symmetric,show 2*k+1+d-i = (2*k+1+d-(i+1))+1 by omega]
    exact h.step _ (by omega)
  · have first : p 0 = 2 := by simp [p,show 1 < d by omega]
    have last : p (2*k) = d+1 := by unfold p; split_ifs <;> omega
    rw [first,last,c.symmetric]
    exact bad

private def rot (k a i : Nat) : Nat :=
  if a+i ≤ 2*k+1 then a+i else a+i-(2*k+2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem rotBound {a i : Nat} (ha : a ≤ 2*k+1) (hi : i ≤ 2*k+1) :
    rot k a i ≤ 2*k+1 := by unfold rot; split <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem rotate (h : EvenRing c b k f) {a : Nat} (ha : a ≤ 2*k+1) :
    EvenRing c b k (fun i => f (rot k a i)) := by
  constructor
  · intro i j hi hj he
    have t := h.inj _ _ (rotBound ha hi) (rotBound ha hj) he
    unfold rot at t
    split_ifs at t <;> omega
  · intro i hi
    by_cases p : a+i = 2*k+1
    · have x : rot k a i = 2*k+1 := by unfold rot; split <;> omega
      have y : rot k a (i+1) = 0 := by unfold rot; split <;> omega
      rw [x,y]
      exact h.wrap
    have e : rot k a (i+1) = rot k a i + 1 := by unfold rot; split_ifs <;> omega
    rw [e]
    exact h.step _ (by unfold rot; split <;> omega)
  · by_cases a0 : a = 0
    · simpa [rot,a0] using h.wrap
    have e : rot k a 0 = rot k a (2*k+1) + 1 := by unfold rot; split_ifs <;> omega
    rw [e]
    exact h.step _ (by unfold rot; split <;> omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem flip (h : EvenRing c b k f) :
    EvenRing c b k (fun i => f (if i = 0 then 0 else 2*k+2-i)) := by
  constructor
  · intro i j hi hj he
    have e := h.inj _ _ (by split <;> omega) (by split <;> omega) he
    split_ifs at e <;> omega
  · intro i hi
    by_cases e : i = 0
    · simp only [e,if_neg (by decide : ¬0+1=0),
        show 2*k+2-(0+1) = 2*k+1 by omega]
      exact (c.symmetric _ _).trans h.wrap
    rw [if_neg e,if_neg (by omega : i+1 ≠ 0),c.symmetric,
      show 2*k+2-i = 2*k+2-(i+1)+1 by omega]
    exact h.step _ (by omega)
  · simp only [if_neg (by omega : 2*k+1 ≠ 0),
      show 2*k+2-(2*k+1) = 1 by omega]
    exact (c.symmetric _ _).trans (h.step 0 (by omega))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem skip (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) {i : Nat} (hi : i ≤ 2*k+1) :
    c.color (f i) (f (rot k i 2)) ≠ b := by
  have hd := h.rotate hi
  intro bad
  have e : rot k i 0 = i := by simp [rot,hi]
  exact hd.forcedChord avoid (show 2 ≤ 2 from le_rfl) (by omega)
    (by rw [e]; exact bad) (hd.step 2 (by omega))

private def oddRun (k d i : Nat) : Nat :=
  if 2*i < d then d-1-2*i else 2*k+1+d-2*i
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem oddBounds (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d%2 = 0)
    {i : Nat} (a : i ≤ k) :
    oddRun k d i ≤ 2*k+1 ∧ oddRun k d i % 2 = 1 := by
  unfold oddRun
  split <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem oddStep (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d%2 = 0)
    {i : Nat} (a : i < k) :
    rot k (oddRun k d (i+1)) 2 = oddRun k d i := by
  unfold rot oddRun
  split_ifs <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem originParity (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b)
    (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d%2 = 0) :
    c.color (f 0) (f d) = r := by
  rcases dual 0 d (by omega) (by omega) (by omega) with e|e
  · exact e
  have last := (dual 2 (d+1) (by omega) (by omega) (by omega)).resolve_right
    (h.forcedChord avoid lo hi e)
  have first : c.color (f (2*k)) (f (d-1)) = r := by
    have t := h.flip.forcedChord avoid (d := 2*k+2-d) (by omega) (by omega) (by
      simpa only [if_true, if_neg (show 2*k+2-d ≠ 0 by omega),
        show 2*k+2-(2*k+2-d) = d by omega] using e)
    apply (dual _ _ (by omega) (by omega) (by omega)).resolve_right
    simpa only [if_neg (by decide : 2 ≠ 0), if_neg (by omega : 2*k+2-d+1 ≠ 0),
      show 2*k+2-2 = 2*k by omega,show 2*k+2-(2*k+2-d+1) = d-1 by omega] using t
  let p := fun i : Nat => if i < k then 2*i+2 else oddRun k d (i-k)
  apply False.elim
  apply avoid
  refine h.shorten (r := r) p ?_ ?_ ?_ ?_
  · intro i hi
    unfold p
    split
    · omega
    · exact (oddBounds lo (by omega) even (by omega : i-k ≤ k)).1
  · intro i j ti tj he
    have ai := oddBounds lo hi even (by omega : i-k ≤ k)
    have aj := oddBounds lo hi even (by omega : j-k ≤ k)
    unfold p at he
    split_ifs at he
    · omega
    · omega
    · omega
    · unfold oddRun at he
      split_ifs at he <;> omega
  · intro i ti
    by_cases e1 : i+1 < k
    · have eq : p (i+1) = rot k (p i) 2 := by unfold p rot; split_ifs <;> omega
      have bound : p i ≤ 2*k+1 := by unfold p; rw [if_pos (by omega : i < k)]; omega
      apply (dual _ _ bound (by unfold p; rw [if_pos e1]; omega)
        (by unfold p; rw [if_pos e1,if_pos (by omega : i < k)]; omega)).resolve_right
      rw [eq]
      exact h.skip hk avoid bound
    by_cases e2 : i+1 = k
    · have a : p i = 2*k := by unfold p; rw [if_pos (by omega : i < k)]; omega
      have z : p (i+1) = d-1 := by unfold p oddRun; split_ifs <;> omega
      rw [a,z]
      exact first
    have a : p i = oddRun k d (i-k) := by unfold p; rw [if_neg (by omega : ¬i < k)]
    have z : p (i+1) = oddRun k d (i-k+1) := by
      unfold p
      rw [if_neg e1,show i+1-k = i-k+1 by omega]
    have pi := (oddBounds lo hi even (by omega : i-k ≤ k)).1
    have qi := (oddBounds lo hi even (by omega : i-k+1 ≤ k)).1
    rw [a,z,c.symmetric]
    apply (dual _ _ qi pi (by unfold oddRun; split_ifs <;> omega)).resolve_right
    have t := h.skip hk avoid qi
    rw [oddStep lo hi even (by omega : i-k < k)] at t
    exact t
  · have a : p 0 = 2 := by unfold p; rw [if_pos (by omega : 0 < k)]
    have z : p (2*k) = d+1 := by unfold p oddRun; split_ifs <;> omega
    rw [a,z,c.symmetric]
    exact last
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem parity (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b)
    {i j : Nat} (hi : i ≤ 2*k+1) (hj : j ≤ 2*k+1)
    (ne : i ≠ j) (same : i%2 = j%2) : c.color (f i) (f j) = r := by
  let d := if i < j then j-i else 2*k+2+j-i
  have e : rot k i d = j := by unfold rot d; split_ifs <;> omega
  have z : rot k i 0 = i := by simp [rot,hi]
  have a : 2 ≤ d := by unfold d; split <;> omega
  have t : d ≤ 2*k := by unfold d; split <;> omega
  have ev : d%2 = 0 := by unfold d; split <;> omega
  have rd : ∀ u v, u ≤ 2*k+1 → v ≤ 2*k+1 → u ≠ v →
      c.color (f (rot k i u)) (f (rot k i v)) = r ∨
      c.color (f (rot k i u)) (f (rot k i v)) = b := by
    intro u v hu hv uv
    exact dual _ _ (rotBound hi hu) (rotBound hi hv)
      (by unfold rot; split_ifs <;> omega)
  have p := (h.rotate hi).originParity hk avoid rd a t ev
  rw [e,z] at p
  exact p
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem parts (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (sub : ∀ i, i ≤ 2*k+1 → f i ∈ S)
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b) :
    ∃ A B : List (Vertex m), (A ++ B).Nodup ∧ (A ++ B) ⊆ S ∧
      A.length = k+1 ∧ B.length = k+1 ∧ Clique c r A ∧ Clique c r B := by
  let L := fun a : Nat => (List.range (k+1)).map (fun i => f (2*i+a))
  have d (a : Nat) (ha : a ≤ 1) : (L a).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have t := h.inj (2*i+a) (2*j+a) (by omega) (by omega) e
    omega
  have s (a : Nat) (ha : a ≤ 1) : L a ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    exact sub _ (by omega)
  have cl (a : Nat) (ha : a ≤ 1) : Clique c r (L a) := by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hi hj
    exact h.parity hk avoid dual (by omega) (by omega)
      (fun e => ne (congrArg f e)) (by omega)
  refine ⟨L 0,L 1,List.nodup_append.mpr ⟨d 0 (by decide),d 1 (by decide),?_⟩,
    List.append_subset.mpr ⟨s 0 (by decide),s 1 (by decide)⟩,by simp [L],by simp [L],
    cl 0 (by decide),cl 1 (by decide)⟩
  intro x hx y hy eq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at hi hj
  have t := h.inj (2*i+0) (2*j+1) (by omega) (by omega) eq
  omega

end EvenRing
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem seedOfStar (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b)
    (nd : (A ++ B).Nodup) (sub : (A ++ B) ⊆ S)
    (a : A.length = k+1) (z : B.length = k+1)
    (ca : Clique c r A) (cb : Clique c r B)
    {u : Vertex m} (hu : u ∈ A)
    (star : ∀ i ∈ A, ∀ j ∈ B, c.color i j = r → i = u) :
    Seed c g k S := by
  have p := List.perm_cons_erase hu
  have q : (A ++ B).Perm (u :: (A.erase u ++ B)) := p.append_right B
  refine ⟨r,b,u,A.erase u,B,rg,bg,rb,q.nodup nd,
    fun _ h => sub (q.mem_iff.mpr h),by rw [List.length_erase_of_mem hu,a]; omega,z,
    fun i hi j hj => ca i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj),cb,?_⟩
  intro i hi j hj
  have ia := List.mem_of_mem_erase hi
  have d := List.nodup_append.mp nd
  exact (dual i (sub (List.mem_append_left _ ia)) j (sub (List.mem_append_right _ hj))
    (d.2.2 i ia j hj)).resolve_left (fun e =>
      d.1.not_mem_erase ((star i ia j hj e) ▸ hi))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem seedOfCliques (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b)
    (nd : (A ++ B).Nodup) (sub : (A ++ B) ⊆ S)
    (a : A.length = k+1) (z : B.length = k+1)
    (ca : Clique c r A) (cb : Clique c r B) :
    Seed c g k S := by
  obtain ⟨da,db,sep⟩ := List.nodup_append.mp nd
  have meet : ∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ B, ∀ t ∈ B,
      c.color x w = r → c.color y t = r → x = y ∨ w = t := by
    intro x hx y hy w hw t ht e e'
    by_contra! bad
    exact avoid (independentCrossings hk da db (by omega) (by omega)
      (List.Subset.refl _) (List.Subset.refl _) sep ca cb
      hx hy hw ht bad.1 bad.2 e e')
  rcases crossingStar (by omega) meet with ⟨u,hu,h⟩|⟨u,hu,h⟩
  · exact seedOfStar rg bg rb dual nd sub a z ca cb hu h
  · have p : (A ++ B).Perm (B ++ A) := List.perm_append_comm
    exact seedOfStar rg bg rb dual (p.nodup nd) (fun _ h => sub (p.mem_iff.mpr h))
      z a cb ca hu (fun i hi j hj e => h j hj i hi ((c.symmetric _ _).trans e))

def EvenSideCycle (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) : Prop :=
  ∃ (b : Color) (f : Fin (2*k+2) → Vertex m),
    b ≠ g ∧ Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i, c.color (f i) (f (next i)) = b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem seedOfEven (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (cycle : EvenSideCycle c g k S) :
    Seed c g k S := by
  obtain ⟨b,v,bg,inj,sub,blue⟩ := cycle
  have third : ∀ b g : Color, b ≠ g → ∃ r : Color,
      r ≠ g ∧ r ≠ b ∧ ∀ e : Color, e ≠ g → e = r ∨ e = b := by decide
  obtain ⟨r,rg,rb,palette⟩ := third b g bg
  have dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b :=
    fun i hi j hj ne => palette _ (free i hi j hj ne)
  let f : Nat → Vertex m := fun i => if h : i < 2*k+2 then v ⟨i,h⟩ else v ⟨0,by omega⟩
  have atI (i : Nat) (hi : i ≤ 2*k+1) : f i = v ⟨i,by omega⟩ :=
    dif_pos (by omega)
  have ring : EvenRing c b k f := by
    constructor
    · intro i j hi hj e
      rw [atI i hi,atI j hj] at e
      exact congrArg Fin.val (inj e)
    · intro i hi
      rw [atI _ (by omega),atI _ (by omega)]
      have h : next (⟨i,by omega⟩ : Fin (2*k+2)) = ⟨i+1,by omega⟩ :=
        Fin.ext (next_val_of_lt (by change i+1 < 2*k+2; omega))
      rw [← h]
      exact blue _
    · rw [atI _ (by omega),atI _ (by omega)]
      have h : next (⟨2*k+1,by omega⟩ : Fin (2*k+2)) = ⟨0,by omega⟩ :=
        Fin.ext (next_val_of_last (by simp))
      rw [← h]
      exact blue _
  have s : ∀ i, i ≤ 2*k+1 → f i ∈ S := fun i hi => by rw [atI _ hi]; exact sub _
  obtain ⟨A,B,d,t,a,z,ca,cb⟩ := ring.parts (r := r) (by omega) avoid s
    (fun i j hi hj ne => dual _ (s _ hi) _ (s _ hj)
      (fun e => ne (ring.inj i j hi hj e)))
  exact seedOfCliques hk avoid rg bg rb dual d t a z ca cb
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sideLawOfEven (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (aux : ∀ U : List (Vertex m), U.Nodup → Free c g U →
      U.length = 3*k+2 → EvenSideCycle c g k U) :
    SideLaw c g k := by
  apply sideLawOfSeed hk avoid
  intro S nd free lo _
  let U := S.take (3*k+2)
  have d : U.Nodup := nd.sublist (List.take_sublist _ _)
  have s : U ⊆ S := List.take_subset _ _
  have len : U.length = 3*k+2 := by simp only [U,List.length_take]; omega
  obtain ⟨b,v,bg,inj,sub,blue⟩ := aux U d
    (fun i hi j hj => free i (s hi) j (s hj)) len
  exact seedOfEven hk avoid free ⟨b,v,bg,inj,fun i => s (sub i),blue⟩

end Erdos556.Repair
end

-- GraphPartition
section
namespace Erdos556

variable {m : Nat}

def IsCompletePartition (G : Color → SimpleGraph (Vertex m)) : Prop :=
  ⊤ = (⨆ k, G k) ∧ Pairwise (fun k l => Disjoint (G k) (G l))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.isCompletePartition (c : Coloring m) : IsCompletePartition c.colourGraph := by
  constructor
  · apply SimpleGraph.ext
    funext x y
    apply propext
    rw [SimpleGraph.top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨c.color x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro k l hkl
    apply SimpleGraph.disjoint_left.mpr
    intro x y hk hl
    exact hkl (hk.2.symm.trans hl.2)

end Erdos556
end

-- PPDCExist
section
namespace Erdos556.PPDC.Dual
open Finset
variable {V : Type}

structure Price (V : Type) where
  b : V → ℤ
  e : V → V → ℤ
  symm : ∀ u v, e u v = e v u

variable (P : Price V)

def term (f : V → ℤ) (o : Option V) : ℤ := o.elim 0 f

def links (e : V → V → ℤ) : List V → ℤ
  | [] => 0
  | x :: l => term (e x) l.head? + links e l

def value (p : List V) : ℤ :=
  term P.b p.head? + links P.e p + term P.b p.getLast?

def wing (v : V) (p : List V) : ℤ :=
  term (P.e v) p.head? + links P.e p + P.b (p.getLast?.getD v)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_snoc (l : List V) (v : V) :
    links P.e (l ++ [v]) = links P.e l + term (P.e v) l.getLast? := by
  induction l with
  | nil => simp [links, term]
  | cons a l ih =>
    cases l with
    | nil => simp [links, term, P.symm a v]
    | cons b l =>
      rw [List.cons_append, links, ih, links.eq_2 P.e a (b :: l)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_reverse (l : List V) : links P.e l.reverse = links P.e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, links_snoc, ih, List.getLast?_reverse, links, add_comm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_split (a b : List V) (v : V) :
    links P.e (a ++ v :: b) = links P.e a + term (P.e v) a.getLast? + links P.e (v :: b) := by
  induction a with
  | nil => simp [links, term]
  | cons x a ih =>
    cases a with
    | nil => simp [links, term, P.symm x v]
    | cons y a =>
      rw [List.cons_append, links, ih, links.eq_2 P.e x (y :: a)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma split_value (a b : List V) (v : V) :
    value P (a.reverse ++ v :: b) = wing P v a + wing P v b := by
  unfold value wing
  rw [links_split, links_reverse, List.getLast?_reverse, links.eq_2 P.e v b]
  have h : term P.b (a.reverse ++ v :: b).head? = P.b (a.getLast?.getD v) := by
    rw [List.head?_append, List.head?_reverse]; cases a.getLast? <;> rfl
  have k : term P.b (a.reverse ++ v :: b).getLast? = P.b (b.getLast?.getD v) := by
    simp [List.getLast?_append, List.getLast?_cons, term]
  rw [h,k]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma value_reverse (l : List V) : value P l.reverse = value P l := by
  unfold value
  rw [links_reverse, List.head?_reverse, List.getLast?_reverse]; omega

variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

def gain (v x : V) : ℤ := if G.Adj v x then max 0 (P.b v + P.e v x - P.b x) else 0

def shift (v : V) : Price V where
  b x := 2 * P.b x + gain P G v x
  e x y := 2 * P.e x y - (if x = v then gain P G v y else 0) -
    (if y = v then gain P G v x else 0)
  symm x y := by rw [P.symm x y]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_shift (v : V) {p : List V} (h : v ∉ p) :
    links (shift P G v).e p = 2 * links P.e p := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [links, links, ih h.2]
    cases p with
    | nil => simp [term]
    | cons b p =>
      have ha : a ≠ v := Ne.symm h.1
      have hb : b ≠ v := fun t => h.2 (by simp [t])
      simp only [List.head?_cons, term, Option.elim_some, shift, if_neg ha, if_neg hb]
      omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma wing_shift (v : V) (a : List V) (h : v ∉ a) (c : (v :: a).IsChain G.Adj) :
    ∃ z : List V, z.Perm a ∧ (v :: z).IsChain G.Adj ∧
      wing (shift P G v) v a ≤ 2 * wing P v z := by
  cases a with
  | nil =>
    refine ⟨[], .refl _, c, ?_⟩
    simp [wing, shift, gain, links, term]
  | cons x l =>
    let y := (l.getLast?).getD x
    have hx : x ≠ v := fun e => h (by simp [e])
    have eq : wing (shift P G v) v (x :: l) =
        2 * wing P v (x :: l) + gain P G v y - gain P G v x := by
      unfold wing
      rw [links_shift P G v h]
      simp only [List.head?_cons, List.getLast?_cons, Option.getD_some, term, Option.elim_some,
        shift, if_neg hx]
      dsimp [y]; omega
    by_cases d : gain P G v y ≤ gain P G v x
    · exact ⟨x :: l, .refl _, c, by omega⟩
    have hp : G.Adj v y := by
      by_contra hh
      simp only [gain, if_neg hh, if_pos c.rel] at d
      omega
    have e : wing P v (x :: l).reverse =
        wing P v (x :: l) + (P.b v + P.e v y - P.b y) - (P.b v + P.e v x - P.b x) := by
      unfold wing
      rw [links_reverse, List.getLast?_reverse, List.head?_reverse]
      simp only [List.getLast?_cons, List.head?_cons, Option.getD_some, term, Option.elim_some]
      dsimp [y]; omega
    refine ⟨(x :: l).reverse, List.reverse_perm _, ?_, ?_⟩
    · apply List.IsChain.cons
      · rw [List.isChain_reverse]
        exact List.IsChain.imp (fun {_ _} h' => h'.symm) (List.isChain_cons_cons.mp c).2
      · simpa [List.head?_reverse, List.getLast?_cons, y] using hp
    · simp only [gain, if_pos hp, if_pos c.rel] at d eq
      omega

def capped (L : ℤ) := ∀ p : List V, p.Nodup → p.IsChain G.Adj → value P p ≤ L
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma split_chain (a b : List V) (v : V) :
    (a.reverse ++ v :: b).IsChain G.Adj ↔
      (v :: a).IsChain G.Adj ∧ (v :: b).IsChain G.Adj := by
  rw [List.isChain_append, List.isChain_reverse, List.getLast?_reverse, List.head?_cons]
  constructor
  · rintro ⟨ha,hb,e⟩
    refine ⟨List.IsChain.cons (ha.imp (fun {_ _} k => k.symm)) ?_,hb⟩
    exact fun y hy => (e y hy v rfl).symm
  · rintro ⟨ha,hb⟩
    refine ⟨List.IsChain.imp (fun {_ _} k => k.symm)
      (show a.IsChain G.Adj from ha.tail), hb, ?_⟩
    intro x hx y hy
    change some v = some y at hy
    obtain rfl := Option.some.inj hy
    cases a with
    | nil => contradiction
    | cons z l =>
      change some z = some x at hx
      obtain rfl := Option.some.inj hx
      exact ha.rel.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma first_gain (v : V) {L : ℤ} (hb : capped P G L) (l : List V)
    (nd : l.Nodup) (hc : l.IsChain G.Adj) (hf : v ∉ l) :
    value P l + term (gain P G v) l.head? ≤ L := by
  have old := hb l nd hc
  cases l with
  | nil => simpa [term] using old
  | cons x xs =>
    by_cases adj : G.Adj v x
    · have he := hb (v :: x :: xs) (List.nodup_cons.mpr ⟨hf,nd⟩)
        (List.isChain_cons_cons.mpr ⟨adj,hc⟩)
      unfold value at he old ⊢
      rw [links] at he
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, gain,
        if_pos adj] at he old ⊢
      omega
    · simpa [gain, term, adj] using old
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma cap_shift (v : V) {L : ℤ} (hb : capped P G L) :
    capped (shift P G v) G (2 * L) := by
  intro p nd hc
  by_cases hv : v ∈ p
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
    rw [← List.reverse_reverse a] at nd hc ⊢
    have ha := (List.nodup_append.mp nd).2.2
    have h1 : v ∉ a.reverse := fun h => ha v (by simpa using h) v (by simp) rfl
    have h2 : v ∉ b := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    obtain ⟨c,d⟩ := (split_chain G a.reverse b v).mp hc
    obtain ⟨x,hx,cx,ex⟩ := wing_shift P G v a.reverse h1 c
    obtain ⟨y,hy,cy,ey⟩ := wing_shift P G v b h2 d
    have perm : (x.reverse ++ v :: y).Perm (a.reverse.reverse ++ v :: b) :=
      ((List.reverse_perm x).trans (hx.trans (List.reverse_perm a.reverse).symm)).append (hy.cons v)
    have h := hb _ (perm.nodup_iff.mpr nd) ((split_chain G x y v).mpr ⟨cx,cy⟩)
    rw [split_value] at h ⊢
    omega
  · have first := first_gain P G v hb p nd hc hv
    have last := first_gain P G v hb p.reverse (List.nodup_reverse.mpr nd)
      (List.isChain_reverse.mpr (hc.imp (fun {_ _} k => k.symm)))
      (by simpa using hv)
    rw [value_reverse, List.head?_reverse] at last
    have mult (o : Option V) : term (shift P G v).b o =
        2 * term P.b o + term (gain P G v) o := by
      cases o <;> simp [term,shift]
    unfold value at first last ⊢
    rw [mult,mult,links_shift P G v hv]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma edge_drop {v w : V} (h : G.Adj v w) :
    (shift (shift P G v) G w).e v w ≤ 0 := by
  have e := P.symm v w
  have hv := h.ne
  have hw := hv.symm
  simp only [shift, gain, if_pos h, if_pos h.symm, if_neg hv, if_neg hw,
    G.loopless.irrefl, ↓reduceIte]
  omega

variable [Fintype V]
def score : ℤ := (∑ x, 2 * P.b x) + ∑ x, ∑ y, if G.Adj x y then P.e x y else 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma score_shift (v : V) : score (shift P G v) G = 2 * score P G := by
  have id (x y : V) : (if G.Adj x y then (shift P G v).e x y else 0) =
      2 * (if G.Adj x y then P.e x y else 0) -
        (if x = v then gain P G v y else 0) -
        (if y = v then gain P G v x else 0) := by
    by_cases h : G.Adj x y
    · simp [shift,h]
    by_cases a : x = v
    · subst x; simp [gain,h]
    by_cases b : y = v
    · subst y
      have hn : ¬G.Adj v x := fun t => h t.symm
      simp [gain,h,hn,a]
    simp [h,a,b]
  have su : (∑ x, ∑ y, if x = v then gain P G v y else 0) =
      ∑ x, gain P G v x := by rw [sum_comm]; simp
  have st : (∑ x, ∑ y, if y = v then gain P G v x else 0) =
      ∑ x, gain P G v x := by simp
  unfold score
  simp only [id, sum_sub_distrib, su, st, ← mul_sum]
  simp only [shift, sum_add_distrib, ← mul_sum]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma score_delete {v w : V} (h : P.e v w ≤ 0)
    [DecidableRel (G.deleteEdges {s(v,w)}).Adj] :
    score P G ≤ score P (G.deleteEdges {s(v,w)}) := by
  unfold score
  apply add_le_add_right
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : G.Adj x y
  · rw [if_pos a]
    split
    · exact le_rfl
    · rename_i no
      have bad : s(x,y) = s(v,w) := by
        by_contra ne
        exact no (SimpleGraph.deleteEdges_adj.mpr ⟨a,ne⟩)
      rcases Sym2.eq_iff.mp bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · rw [P.symm]; exact h
  · simp [a]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma dual_bound (L : ℤ) (hb : capped P G L) :
    score P G ≤ L * Fintype.card V := by
  classical
  induction hk : G.edgeFinset.card using Nat.strongRecOn generalizing G P L with
  | ind k ih =>
    by_cases he : ∃ v w, G.Adj v w
    · obtain ⟨v,w,h⟩ := he
      let H := G.deleteEdges {s(v,w)}
      have hl : H < G := by
        refine lt_of_le_not_ge (SimpleGraph.deleteEdges_le _) (fun rev => ?_)
        exact (SimpleGraph.deleteEdges_adj.mp (rev h)).2 rfl
      have sh : H.edgeFinset.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hl)
      let Q := shift (shift P G v) G w
      have cap : capped Q H (2 * (2 * L)) := by
        intro p nd ch
        exact cap_shift _ G w (cap_shift P G v hb) p nd
          (ch.imp (fun {_ _} t => hl.le t))
      have step := ih H.edgeFinset.card sh Q H _ cap rfl
      have le := score_delete Q G (edge_drop P G h)
      change score Q G ≤ score Q H at le
      have eq : score Q G = 2 * (2 * score P G) := by
        unfold Q
        rw [score_shift, score_shift]
      rw [mul_assoc, mul_assoc] at step
      omega
    · have no (a b : V) : ¬ G.Adj a b := fun t => he ⟨_,_,t⟩
      have hv (a : V) : 2 * P.b a ≤ L := by
        have := hb [a] (by simp) (by simp)
        simpa [value, links, term, two_mul] using this
      simp only [score, if_neg (no _ _), Finset.sum_const_zero, add_zero]
      calc
        _ ≤ ∑ _ : V, L := Finset.sum_le_sum fun a _ => hv a
        _ = _ := by simp [mul_comm]

def pricing (w : V → ℕ) : Price V where
  b x := w x
  e x y := (w x : ℤ) + w y
  symm _ _ := add_comm _ _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [Fintype V] in
lemma value_pricing (w : V → ℕ) (p : List V) :
    value (pricing w) p = 2 * ((p.map w).sum : ℤ) := by
  induction p with
  | nil => simp [value, links, term]
  | cons a p ih =>
    cases p with
    | nil => simp [value, links, term, pricing, two_mul]
    | cons b p =>
      unfold value at ih ⊢
      rw [links]
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, pricing,
        List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma score_pricing (w : V → ℕ) :
    score (pricing w) G = 2 * ((∑ x, w x * (G.degree x + 1)) : ℕ) := by
  have sym :
      (∑ x, ∑ y, if G.Adj x y then (w y : ℤ) else 0) =
      (∑ x, ∑ y, if G.Adj x y then (w x : ℤ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      if_congr (G.adj_comm y x) rfl rfl
  have rows (x : V) : (∑ y, if G.Adj x y then (w x : ℤ) else 0) =
      (w x : ℤ) * (G.degree x : ℤ) := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have spl (x y : V) :
      (if G.Adj x y then (pricing w).e x y else 0) =
      (if G.Adj x y then (w x : ℤ) else 0) + (if G.Adj x y then (w y : ℤ) else 0) := by
    split <;> simp [pricing]
  unfold score
  simp only [spl, Finset.sum_add_distrib, sym, rows]
  simp only [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_add, mul_add, mul_one, ← Finset.mul_sum, pricing]
  omega

end Erdos556.PPDC.Dual

namespace Erdos556.PPDC
open Dual
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem weighted_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (l : ℕ)
    (budget : ∀ p : List V, p.Nodup → p.IsChain G.Adj → (p.map w).sum ≤ l) :
    (∑ x, w x * (G.degree x + 1)) ≤ l * Fintype.card V := by
  classical
  have hb : capped (pricing w) G (2 * (l : ℤ)) := by
    intro p nd ch
    rw [value_pricing]
    have := budget p nd ch
    omega
  have bound := dual_bound (pricing w) G _ hb
  rw [score_pricing, mul_assoc, ← Nat.cast_mul] at bound
  omega

end Erdos556.PPDC
end

-- ColourCount
section
namespace Erdos556

variable {m B : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.sum_colour_edges (c : Coloring m) :
    (∑ k : Color, (c.colourGraph k).edgeFinset.card) = m.choose 2 := by
  let E := fun k => (c.colourGraph k).edgeFinset
  obtain ⟨cover, separated⟩ := c.isCompletePartition
  have hd : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact SimpleGraph.disjoint_edgeFinset.mpr (separated hkl)
  have hu : Finset.univ.biUnion E = (⊤ : SimpleGraph (Vertex m)).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [cover, SimpleGraph.iSup_adj]
  calc
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hd).symm
    _ = m.choose 2 := by
      rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem exists_colour_above (c : Coloring m) (hB : 3 * B < m.choose 2) :
    ∃ k, B < (c.colourGraph k).edgeFinset.card := by
  by_contra h
  apply (not_le.mpr hB)
  rw [← c.sum_colour_edges]
  calc
    _ ≤ ∑ _k : Color, B := Finset.sum_le_sum fun k _ => le_of_not_gt fun hk => h ⟨k, hk⟩
    _ = 3 * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Erdos556
end

-- SixBase
section
namespace Erdos556.Six
open Finset

variable {V : Type}

def NoSix (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ U, ∀ f ∈ U,
    [a,b,c,d,e,f].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → G.Adj e f → G.Adj f a → False

def NoFive (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
    [a,b,c,d,e].Nodup → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def N (U : Finset V) (v : V) := U.filter (G.Adj v)
def d (U : Finset V) (v : V) : ℕ := (N G U v).card

def Protected (A T : Finset V) : Prop :=
  T ⊆ A ∧ (∑ x ∈ A, d G A x) ≤ 2 * A.card + T.card ∧
  (∀ x ∈ T, N G A x ⊆ T) ∧
  (∀ x ∈ T, d G A x ≤ 3) ∧
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → ∃ a ∈ A, ∃ b ∈ A,
    [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b)

def H (A B : Finset V) := B.filter fun y => 2 ≤ d G A y
def excess (A B : Finset V) := ∑ y ∈ H G A B, (d G A y - 2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega

end Erdos556.Six
end

-- SixCore
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V]

structure Around (G : SimpleGraph V) [DecidableRel G.Adj] (U A B T : Finset V)
    (v : V) : Prop where
  center : v ∈ U
  near : A = N G U v
  far : B = U \ insert v A
  guard : Protected G A T
  free : NoSix G U

namespace Around
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U A B T : Finset V} {v : V}
    (s : Around G U A B T v)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem part : insert v A ⊆ U ∧ v ∉ A ∧ Disjoint (insert v A) B ∧ insert v A ∪ B = U := by
  have h : insert v A ⊆ U := insert_subset s.center (s.near ▸ filter_subset _ _)
  rw [s.far]
  exact ⟨h, by simp [s.near, N], disjoint_sdiff, union_sdiff_of_subset h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cost :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + T.card + B.card + (H G A B).card + excess G A B := by
  have h : H G A B ⊆ B := filter_subset _ _
  have lo : ∑ y ∈ B \ H G A B, d G A y ≤ (B \ H G A B).card := by
    rw [← mul_one (B \ H G A B).card, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    exact Nat.le_of_lt_succ (lt_of_not_ge fun hd => hn (mem_filter.mpr ⟨hy, hd⟩))
  have hi : ∑ y ∈ H G A B, d G A y = 2 * (H G A B).card + excess G A B := by
    unfold excess
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => (Nat.add_sub_of_le (mem_filter.mp hy).2).symm
  have eq : ∑ x ∈ A, d G U x =
      A.card + ∑ x ∈ A, d G A x + ∑ y ∈ B, d G A y := by
    rw [← s.part.2.2.2, ← sum_cross G A B]
    conv => rhs; lhs; lhs; rw [← mul_one A.card, ← smul_eq_mul, ← sum_const]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have av : G.Adj x v := ((mem_filter.mp (s.near ▸ hx : x ∈ N G U v)).2).symm
    rw [d_union _ _ _ _ s.part.2.2.1]
    simp [d, N, filter_insert, av, s.part.2.1, Nat.add_comm]
  have := card_sdiff_add_card_eq_card h
  have := sum_sdiff (f := d G A) h
  have := s.guard.2.1
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fromA {x : V} (hx : x ∈ A) : x ∈ U ∧ G.Adj v x :=
  mem_filter.mp (s.near ▸ hx : x ∈ N G U v)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fromB {r : V} (hr : r ∈ B) :
    r ∈ U ∧ r ≠ v ∧ ∀ x ∈ A, r ≠ x := by
  rw [s.far] at hr
  obtain ⟨hu, h⟩ := mem_sdiff.mp hr
  exact ⟨hu, fun e => h (mem_insert.mpr (.inl e)),
    fun x hx e => h (mem_insert.mpr (.inr (e ▸ hx)))⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem avoid {r : V} (hr : r ∈ H G A B) : N G A r ⊆ A \ T := by
  obtain ⟨rb, two⟩ := mem_filter.mp hr
  obtain ⟨ru, rv, ra⟩ := s.fromB rb
  intro x hx
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨xa, fun xt => ?_⟩
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A r) two x
  obtain ⟨ya, ry⟩ := mem_filter.mp hy
  obtain ⟨a, ha, b, hb, nd, xa', ab⟩ := s.guard.2.2.2.2 x xt y ya yx.symm
  obtain ⟨au, va⟩ := s.fromA ha
  obtain ⟨bu, vb⟩ := s.fromA hb
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨xy, xaa, xb⟩, ⟨ya', yb⟩, ab'⟩ := nd
  rcases ab with ab | yb'
  · refine s.free v s.center y yu r ru x xu a au b bu ?_ vy ry.symm rx xa' ab vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, yx, ry.ne.symm, ya', yb,
      ra _ ha, ra _ hb, rx.ne, xaa, xb, ab']
  · refine s.free v s.center a au x xu r ru y yu b bu ?_ va xa'.symm rx.symm ry yb' vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, (Ne.symm xaa), (ra _ ha).symm,
      (Ne.symm ya'), ab', rx.ne.symm, xy, xb, ry.ne, ra _ hb, yb]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem separate {r q : V} (hr : r ∈ H G A B) (hq : q ∈ H G A B)
    (rq : r ≠ q) (three : 2 < d G A r) : Disjoint (N G A r) (N G A q) := by
  obtain ⟨ru, rv, ra⟩ := s.fromB (mem_filter.mp hr).1
  obtain ⟨qu, qv, qa⟩ := s.fromB (mem_filter.mp hq).1
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  have qx := (mem_filter.mp hx').2
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A q) (mem_filter.mp hq).2 x
  obtain ⟨ya, qy⟩ := mem_filter.mp hy
  obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y}) (t := N G A r) (card_le_two.trans_lt three)
  obtain ⟨za, rz⟩ := mem_filter.mp hz
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  obtain ⟨zu, vz⟩ := s.fromA za
  refine s.free v s.center z zu r ru x xu q qu y yu ?_ vz rz.symm rx qx.symm qy vy.symm
  simp [vz.ne, vx.ne, vy.ne, rv.symm, qv.symm, rz.ne.symm, hn.1, (qa _ za).symm,
    hn.2, rx.ne, rq, ra _ ya, qx.ne.symm, yx.symm, qy.ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem spend (S : Finset V) (hs : S ⊆ H G A B) (ne : S.Nonempty) :
    2 + ∑ r ∈ S, (d G A r - 2) ≤ (S.biUnion (N G A)).card := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases pos : ∃ r ∈ S, 2 < d G A r
    · obtain ⟨r, hr, rd⟩ := pos
      have sub := (erase_subset r S).trans hs
      have dis : Disjoint (N G A r) ((S.erase r).biUnion (N G A)) := by
        rw [disjoint_biUnion_right]
        exact fun q hq => s.separate (hs hr) (sub hq) (mem_erase.mp hq).1.symm rd
      have hu : S.biUnion (N G A) = N G A r ∪ (S.erase r).biUnion (N G A) := by
        rw [← biUnion_insert, insert_erase hr]
      rw [hu, card_union_of_disjoint dis, ← add_sum_erase _ _ hr]
      change _ ≤ d G A r + _
      by_cases rem : (S.erase r).Nonempty
      · have := ih _ (erase_ssubset hr) sub rem
        omega
      · rw [not_nonempty_iff_eq_empty.mp rem, sum_empty]
        omega
    · obtain ⟨r, hr⟩ := ne
      have h0 : ∑ q ∈ S, (d G A q - 2) = 0 :=
        sum_eq_zero fun q hq => Nat.sub_eq_zero_of_le (le_of_not_gt fun h => pos ⟨q,hq,h⟩)
      rw [h0, add_zero]
      exact (mem_filter.mp (hs hr)).2.trans (card_le_card (subset_biUnion_of_mem _ hr))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem oneCap (h : (H G A B).card = 1) : 2 + excess G A B + T.card ≤ A.card := by
  have hs := s.spend (H G A B) (Subset.refl _) (card_pos.mp (by omega))
  have sub : (H G A B).biUnion (N G A) ⊆ A \ T :=
    biUnion_subset_iff_forall_subset.mpr fun _ hr => s.avoid hr
  exact (Nat.add_le_add_right (hs.trans (card_le_card sub)) _).trans_eq
    (card_sdiff_add_card_eq_card s.guard.1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem manyCap (h : 2 ≤ (H G A B).card) (p : 0 < excess G A B) :
    4 + excess G A B + T.card ≤ A.card := by
  obtain ⟨r,hr,rd⟩ : ∃ r ∈ H G A B, 2 < d G A r := by
    by_contra hn
    exact p.ne' (sum_eq_zero fun q hq =>
      Nat.sub_eq_zero_of_le (le_of_not_gt fun hd => hn ⟨q,hq,hd⟩))
  let S := (H G A B).erase r
  have sub : S ⊆ H G A B := erase_subset _ _
  have hs := s.spend S sub (card_pos.mp (by unfold S; rw [card_erase_of_mem hr]; omega))
  have dis : Disjoint (N G A r) (S.biUnion (N G A)) := by
    rw [disjoint_biUnion_right]
    exact fun q hq => s.separate hr (sub hq) (mem_erase.mp hq).1.symm rd
  have inc : N G A r ∪ S.biUnion (N G A) ⊆ A \ T :=
    union_subset (s.avoid hr) (biUnion_subset_iff_forall_subset.mpr fun _ hq => s.avoid (sub hq))
  have le := card_le_card inc
  rw [card_union_of_disjoint dis] at le
  change d G A r + _ ≤ _ at le
  have := card_sdiff_add_card_eq_card s.guard.1
  unfold excess
  rw [← add_sum_erase _ _ hr]
  unfold S at *
  omega

end Around
end Erdos556.Six
end

-- P5
section
namespace Erdos556.Six
open Finset

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}

private def Square (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, [x,a,b,c].Nodup ∧
    G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem Square.lift {R : Finset V} {x : V} (h : Square G R x) (sub : R ⊆ A) :
    Square G A x := by
  obtain ⟨a,ha,b,hb,c,hc,edges⟩ := h
  exact ⟨a,sub ha,b,sub hb,c,sub hc,edges⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem NoFive.restrict {R : Finset V} (h : NoFive G A) (sub : R ⊆ A) : NoFive G R :=
  fun a ha b hb c hc d hd e he => h a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he)

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem closed {x : V} (free : NoFive G A) (hx : x ∈ A) (sq : Square G A x) :
    (∀ y ∈ N G A x, Square G A y) ∧ d G A x ≤ 3 := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have sub : N G A x ⊆ {a,b,c} := by
    intro y hy
    obtain ⟨hy, xy⟩ := mem_filter.mp hy
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    refine free y hy x hx a ha b hb c hc (List.nodup_cons.mpr ⟨?_,nd⟩) xy.symm xa ab bc
    simp [xy.ne.symm, hn.1, hn.2.1, hn.2.2]
  refine ⟨?_, (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two _))⟩
  intro y hy
  have hy' := sub hy
  simp only [mem_insert, mem_singleton] at hy'
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  rcases hy' with rfl | rfl | rfl
  · exact ⟨b,hb,c,hc,x,hx,by simp [ab.ne,ac,xa.ne.symm,bc.ne,xb.symm,cx.ne],
      ab,bc,cx,xa⟩
  · exact ⟨c,hc,x,hx,a,ha,by simp [bc.ne,xb.symm,ab.ne.symm,cx.ne,ac.symm,xa.ne],
      bc,cx,xa,ab⟩
  · exact ⟨x,hx,a,ha,b,hb,by simp [cx.ne,ac.symm,bc.ne.symm,xa.ne,xb,ab.ne],
      cx,xa,ab,bc⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem guard_pair {x y : V} (sq : Square G A x) (xy : x ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b) := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  by_cases ya : y = a
  · subst y
    exact ⟨c,hc,b,hb,by simp [xa.ne, cx.ne.symm, xb, ac, ab.ne, bc.ne.symm],
      cx.symm, .inl bc.symm⟩
  by_cases yb : y = b
  · subst y
    exact ⟨a,ha,c,hc,by simp [xb,xa.ne,cx.ne.symm,ab.ne.symm,bc.ne,ac],xa,.inr bc⟩
  exact ⟨a,ha,b,hb,by simp [xy,xa.ne,xb,ya,yb,ab.ne],xa,.inl ab⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem lowCore (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x)
    (lo : ∀ x ∈ A, 2 ≤ d G A x) (x : V) (hx : x ∈ A) : d G A x ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha⟩ := (card_pos (s := N G A x)).mp (by exact lt_trans (by decide : 0 < 2) big)
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨b,hb,bx⟩ := exists_mem_ne (s := N G A a) (lo a ha) x
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := N G A x) (card_le_two.trans_lt big)
  obtain ⟨hc,xc⟩ := mem_filter.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hn
  have nb : ¬ G.Adj b c := fun bc => none x hx ⟨a,ha,b,hb,c,hc,
    by simp [xa.ne,bx.symm,xc.ne,ab.ne,Ne.symm hn.1,Ne.symm hn.2],xa,ab,bc,xc.symm⟩
  have xb : G.Adj x b := by
    obtain ⟨z,hz,za⟩ := exists_mem_ne (s := N G A b) (lo b hb) a
    obtain ⟨hz,bz⟩ := mem_filter.mp hz
    by_cases zx : z = x
    · exact zx ▸ bz.symm
    have zc : z ≠ c := fun e => nb (e ▸ bz)
    exact False.elim (free z hz b hb a ha x hx c hc
      (by simp [bz.ne.symm,za,zx,zc,ab.ne.symm,bx,Ne.symm hn.2,xa.ne.symm,Ne.symm hn.1,xc.ne])
      bz.symm ab.symm xa.symm xc)
  obtain ⟨z,hz,zx⟩ := exists_mem_ne (s := N G A c) (lo c hc) x
  obtain ⟨hz,cz⟩ := mem_filter.mp hz
  by_cases za : z = a
  · subst z
    exact none x hx ⟨b,hb,a,ha,c,hc,
      by simp [xb.ne,xa.ne,xc.ne,ab.ne.symm,Ne.symm hn.2,Ne.symm hn.1],xb,ab.symm,cz.symm,xc.symm⟩
  have zb : z ≠ b := fun e => nb (e ▸ cz.symm)
  exact free z hz c hc x hx a ha b hb
    (by simp [cz.ne.symm,zx,za,zb,xc.ne.symm,hn.1,hn.2,xa.ne,xb.ne,ab.ne])
    cz.symm xc.symm xa ab
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem forestCost (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x) :
    ∑ x ∈ A, d G A x ≤ 2 * A.card := by
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases lo : ∀ x ∈ A, 2 ≤ d G A x
    · rw [mul_comm, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (lowCore free none lo)
    push Not at lo
    obtain ⟨x,hx,small⟩ := lo
    have sub : ({x} : Finset V) ⊆ A := singleton_subset_iff.mpr hx
    have cut := degrees_cut G A _ sub
    have css := card_sdiff_add_card_eq_card sub
    have ss : A \ {x} ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (mem_singleton_self x)
    have cost := ih _ ss (free.restrict ss.1) fun y hy sq => none y (ss.1 hy) (sq.lift ss.1)
    have eq := d_cut G A _ x sub
    have iso : d G {x} x = 0 := by simp [d,N]
    rw [sum_singleton, sum_singleton] at cut
    rw [card_singleton] at css
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem p5_bound (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (free : NoFive G A) : ∃ T, Protected G A T := by
  classical
  let T := A.filter (Square G A)
  have sub : T ⊆ A := filter_subset _ _
  have enclosed : ∀ x ∈ T, N G A x ⊆ T := by
    intro x hx y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
      (closed free (sub hx) (mem_filter.mp hx).2).1 y hy⟩
  have bound : ∀ x ∈ T, d G A x ≤ 3 := fun _ hx =>
    (closed free (sub hx) (mem_filter.mp hx).2).2
  refine ⟨T,sub,?_,enclosed,bound,fun _ hx _ _ h => guard_pair (mem_filter.mp hx).2 h⟩
  have cost := forestCost (free.restrict (show A \ T ⊆ A from sdiff_subset)) (by
    intro x hx sq
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, sq.lift sdiff_subset⟩))
  have zero : ∑ x ∈ T, d G (A \ T) x = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    exact (mem_sdiff.mp hy).2 (enclosed x hx (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,xy⟩))
  have le : ∑ x ∈ T, d G T x ≤ T.card * 3 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have h := bound x hx
    rw [d_cut G A T x sub] at h
    omega
  have := card_sdiff_add_card_eq_card sub
  rw [degrees_cut _ _ _ sub,zero]
  omega

end Erdos556.Six
end

-- SixLocal
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U A B T : Finset V} {v : V}

namespace Around
variable (s : Around G U A B T v)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sparseB {u : V} (hu : u ∈ B) : d G (H G A B) u ≤ 1 := by
  apply card_le_one.mpr
  intro r hr q hq
  by_contra rq
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨hq,uq⟩ := mem_filter.mp hq
  obtain ⟨rb,r2⟩ := mem_filter.mp hr
  obtain ⟨qb,q2⟩ := mem_filter.mp hq
  obtain ⟨x,hx,_⟩ := exists_mem_ne (s := N G A r) r2 v
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := N G A q) q2 x
  obtain ⟨xa,rx⟩ := mem_filter.mp hx
  obtain ⟨ya,qy⟩ := mem_filter.mp hy
  obtain ⟨xu,vx⟩ := mem_filter.mp (s.near ▸ xa : x ∈ N G U v)
  obtain ⟨yu,vy⟩ := mem_filter.mp (s.near ▸ ya : y ∈ N G U v)
  have diff : ∀ z ∈ B, z ≠ v ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have nh := (mem_sdiff.mp (s.far ▸ hz : z ∈ U \ insert v A)).2
    exact ⟨fun e => nh (mem_insert.mpr (.inl e)), fun e => nh (mem_insert.mpr (.inr (e ▸ xa))),
      fun e => nh (mem_insert.mpr (.inr (e ▸ ya)))⟩
  have sub : B ⊆ U := s.far ▸ sdiff_subset
  obtain ⟨rv,_,ry⟩ := diff r rb
  obtain ⟨qv,qx,_⟩ := diff q qb
  obtain ⟨uv,ux,uy⟩ := diff u hu
  refine s.free v s.center x xu r (sub rb) u (sub hu) q (sub qb) y yu ?_
    vx rx.symm ur.symm uq qy vy.symm
  simp [vx.ne,rv.symm,uv.symm,qv.symm,vy.ne,rx.ne.symm,ux.symm,qx.symm,yx.symm,
    ur.ne.symm,rq,ry,uq.ne,uy,qy.ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x) :
    k * (H G A B).card ≤ B.card + excess G A B := by
  have budget : ∑ r ∈ H G A B, d G B r ≤ B.card := by
    rw [sum_cross, ← mul_one B.card, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hu => s.sparseB hu
  have h : k * (H G A B).card ≤ ∑ r ∈ H G A B, (d G B r + (d G A r - 2)) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨ru,rn⟩ := mem_sdiff.mp (s.far ▸ (mem_filter.mp hr).1 : r ∈ U \ insert v A)
    have rv : ¬ G.Adj r v := fun e => rn (mem_insert.mpr (.inr
      (s.near.symm ▸ (mem_filter.mpr ⟨ru,e.symm⟩ : r ∈ N G U v))))
    have kk := lo r ru
    rw [← s.part.2.2.2, d_union _ _ _ _ s.part.2.2.1] at kk
    have eq : d G (insert v A) r = d G A r := by simp [d,N,filter_insert,rv]
    omega
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_right budget _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem localBudget :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + B.card + (H G A B).card + A.card ∧
    ((H G A B).card ≤ 1 ∨
      (excess G A B = 0 ∧ 2 + T.card ≤ A.card) ∨ 4 + excess G A B + T.card ≤ A.card) := by
  have le := s.cost
  have t := card_le_card s.guard.1
  rcases Nat.eq_zero_or_pos (H G A B).card with z|pos
  · have eq : excess G A B = 0 := by simp [excess,card_eq_zero.mp z]
    omega
  by_cases one : (H G A B).card = 1
  · have := s.oneCap one
    omega
  by_cases zero : excess G A B = 0
  · obtain ⟨r,hr⟩ := card_pos.mp pos
    have h : 2 ≤ (A \ T).card := (mem_filter.mp hr).2.trans (card_le_card (s.avoid hr))
    have := card_sdiff_add_card_eq_card s.guard.1
    omega
  have := s.manyCap (by omega) (by omega)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem balance (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 2 * (∑ x ∈ A, d G U x) + 21 * A.card ≤ 2 * (A.card * A.card) + 137) ∧
    (k = 3 → 3 * (∑ x ∈ A, d G U x) + 31 * A.card ≤ 3 * (A.card * A.card) + 200) := by
  have eq := card_sdiff_add_card_eq_card s.part.1
  rw [← s.far, card_insert_of_notMem s.part.2.1] at eq
  have h := s.heavy k lo
  have le := s.cost
  obtain ⟨basic,alt⟩ := s.localBudget
  have tan (a m : ℕ) : (2 * m + 1) * a ≤ a * a + m * (m + 1) := by
    rcases le_or_gt a m with p|p
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le p
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b a]
      omega
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ a from p)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b m]
      omega
  have six := tan A.card 6
  have seven := tan A.card 7
  rcases regime with ⟨r,n⟩|⟨r,n⟩ <;> subst k <;> omega

end Around
end Erdos556.Six
end

-- Six
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
private theorem cancelSquares (k p q : ℕ)
    (pt : ∀ v ∈ U, k * (∑ x ∈ N G U v, d G U x) + p * d G U v ≤
      k * (d G U v * d G U v) + q) :
    p * (∑ x ∈ U, d G U x) ≤ U.card * q := by
  have h := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_cross_weighted, sum_const, smul_eq_mul] at h
  exact Nat.le_of_add_le_add_left h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem coreEstimate (free : NoSix G U) (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 21 * (∑ x ∈ U, d G U x) ≤ U.card * 137) ∧
    (k = 3 → 31 * (∑ x ∈ U, d G U x) ≤ U.card * 200) := by
  have pt (v : V) (hv : v ∈ U) :
      (k = 2 → 2 * (∑ x ∈ N G U v, d G U x) + 21 * d G U v ≤
        2 * (d G U v * d G U v) + 137) ∧
      (k = 3 → 3 * (∑ x ∈ N G U v, d G U x) + 31 * d G U v ≤
        3 * (d G U v * d G U v) + 200) := by
    obtain ⟨T,ht⟩ := p5_bound G _ (five_free hv free)
    exact (Around.mk hv rfl rfl ht free).balance k lo regime
  exact ⟨fun e => cancelSquares 2 _ _ fun v hv => (pt v hv).1 e,
    fun e => cancelSquares 3 _ _ fun v hv => (pt v hv).2 e⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem peel {v : V} (hv : v ∈ U) :
    (∑ x ∈ U, d G U x) = (∑ x ∈ U \ {v}, d G (U \ {v}) x) + 2 * d G U v := by
  have sub := singleton_subset_iff.mpr hv
  have iso : d G {v} v = 0 := by simp [d,N]
  rw [degrees_cut _ _ _ sub, sum_singleton, sum_singleton, d_cut G U {v} v sub, iso,
    add_zero, add_zero]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem restrictSix (free : NoSix G U) {S : Finset V} (sub : S ⊆ U) : NoSix G S :=
  fun a ha b hb c hc d hd e he f hf =>
    free a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he) f (sub hf)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem smallWindow (free : NoSix G U) (order : U.card ≤ 20) :
    ∑ x ∈ U, d G U x < 6 * U.card + 12 := by
  induction U using strongInductionOn with
  | _ U ih =>
    by_cases lo : ∀ x ∈ U, 2 + 2 ≤ d G U x
    · have := (coreEstimate free 2 lo (.inl ⟨rfl,order⟩)).1 rfl
      omega
    push Not at lo
    obtain ⟨v,hv,small⟩ := lo
    have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
    rw [card_singleton] at eq
    have ss : U \ {v} ⊂ U := ⟨sdiff_subset,
      fun h => (mem_sdiff.mp (h hv)).2 (mem_singleton_self v)⟩
    have := ih _ ss (restrictSix free ss.1) (by omega)
    rw [peel (G := G) hv]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cap21 (free : NoSix G U) (order : U.card = 21) :
    ∑ x ∈ U, d G U x < 140 := by
  by_cases lo : ∀ x ∈ U, 3 + 2 ≤ d G U x
  · have := (coreEstimate free 3 lo (.inr ⟨rfl,order⟩)).2 rfl
    omega
  push Not at lo
  obtain ⟨v,hv,small⟩ := lo
  have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
  rw [card_singleton] at eq
  have := smallWindow (restrictSix free (show U \ {v} ⊆ U from sdiff_subset)) (by omega)
  rw [peel (G := G) hv]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem avoidColour (c : Coloring 21) (h : ¬ HasMonoCycle c 6) (k : Color) :
    NoSix (c.colourGraph k) univ := by
  intro a _ b _ x _ y _ z _ w _ nd ab bx xy yz zw wa
  apply h
  refine ⟨[a,b,x,y,z,w].get,k,fun _ _ e => nd.get_inj_iff.mp e,?_⟩
  intro i
  fin_cases i
  · exact ab.2
  · exact bx.2
  · exact xy.2
  · exact yz.2
  · exact zw.2
  · exact wa.2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_six : RamseyCycle 6 21 := by
  intro c
  by_contra h
  obtain ⟨k,large⟩ := exists_colour_above (B := 69) c (by decide)
  let F := c.colourGraph k
  have small := cap21 (avoidColour c h k) (by simp [Vertex])
  have eq (v : Vertex 21) : d F univ v = F.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  change ∑ v, d F univ v < 140 at small
  simp only [eq, SimpleGraph.sum_degrees_eq_twice_card_edges] at small
  change 69 < F.edgeFinset.card at large
  omega

end Erdos556.Six
end

-- LevelsArithmetic
section
namespace Erdos556.Levels

def pairs (m : ℕ) : ℕ := m * (m - 1) / 2

private def entry (data i : ℕ) : ℕ := (data / 1000^i) % 1000

def p6 : ℕ → ℕ := entry
  257248240232224216208201193185178171163156149142135129122116109103097091085079073068062057052047042038033029025021017014010006003001000000

def p8 : ℕ → ℕ := entry
  292281270260250240231221211202193184176167159151142135128120113106098092086080074069062057052049043038033029025022021015010006003001000000

def p10 : ℕ → ℕ := entry
  299289279270260249240230220211203196187177169160151144137131123115109102095088083081073064058053048044039037036028021015010006003001000000

def p12 : ℕ → ℕ := entry
  316305296287277267257248238227217208201194184174167160154145136128123121111100092086080074069063058056055045036028021015010006003001000000

def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allTo f n
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extract {f : ℕ → Bool} {m i : ℕ} (h : allTo f m = true) (le : i ≤ m) :
    f i = true := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ m ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)

private def baseCheck (m : ℕ) : Bool :=
  let x := p6 m + 1
  decide (pairs m < x) ||
    (decide (22 * m ≤ 20 * x) &&
      decide (22 * m * x + 12 * (m - 1) * m * m < 20 * x * x))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem baseTable : allTo baseCheck 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem baseBound (m e : ℕ) (hm : m ≤ 45) (he : e ≤ pairs m)
    (quad : 20 * e * e ≤ 22 * m * e + 12 * (m - 1) * m * m) : e ≤ p6 m := by
  have tab := extract baseTable hm
  simp only [baseCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at tab
  by_contra bad
  let x := p6 m + 1
  have inc : x ≤ e := by omega
  rcases tab with trivial | ⟨slope, gap⟩
  · omega
  · have right := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 20 inc)
    have left := Nat.mul_le_mul_right (e - x) slope
    rw [Nat.mul_sub, Nat.mul_sub] at left
    have a := Nat.mul_le_mul_left (22 * m) inc
    have b := Nat.mul_le_mul_left (20 * x) inc
    unfold x at *
    omega

def nearCheck (l : ℕ) (p q : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then decide (pairs M ≤ p M) else
  let m := M - l
  decide (q M ≤ p M) &&
    decide (pairs l + p (m - 1) + l + m - 1 ≤ p M) &&
    allTo (fun u => decide (pairs l + p u + 2 * m ≤ p M + u)) m

def cut (budget target a d sub one zh : ℕ) : Bool :=
  decide (budget + sub + 2 * one + zh + (d + 1) * a < (d + 2) * (target + 1)) ||
  decide (budget + sub + one + d * a < (d + 1) * (target + 1)) ||
  (decide (1 ≤ d) && decide (budget + sub + (d - 1) * a < d * (target + 1)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutSound {budget target a d sub one zh E A : ℕ}
    (ha : A ≤ a) (h0 : d * E + A ≤ budget + sub)
    (h1 : (d + 1) * E + A ≤ budget + sub + one)
    (h2 : (d + 2) * E + A ≤ budget + sub + 2 * one + zh)
    (hc : cut budget target a d sub one zh = true) : E + A ≤ target := by
  by_contra bad
  have inc : target + 1 ≤ E + A := by omega
  simp only [cut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((c | c) | ⟨hd, c⟩)
  · have u := Nat.mul_le_mul_left (d + 2) inc
    have v := Nat.mul_le_mul_left (d + 1) ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    rw [Nat.add_mul _ _ A] at v
    omega
  · have u := Nat.mul_le_mul_left (d + 1) inc
    have v := Nat.mul_le_mul_left d ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    omega
  · have u := Nat.mul_le_mul_left d inc
    have v := Nat.mul_le_mul_left (d - 1) ha
    rw [Nat.mul_add _ E A] at u
    rw [Nat.sub_mul _ _ A] at v
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near8 : allTo (nearCheck 6 p8 p6) 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem near10 : allTo (nearCheck 8 p10 p8) 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem near12 : allTo (nearCheck 10 p12 p10) 45 = true := by decide +kernel

def tailCheck (budget target a one zh step : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, d, sub => cut budget target a d sub one zh
  | r + 1, d, sub =>
    cut budget target a d sub one zh ||
      tailCheck budget target a one zh step r (d + 1) (sub + step)

def tree (p : ℕ → ℕ) (l m target low tail z h : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, alpha, d, sub =>
    let a := alpha + tail
    decide (p m + a ≤ target) ||
      tailCheck (l * m) target a (p z + z * (m - z - h)) (z * h) (p (m - 1)) tail d sub
  | r + 1, top, alpha, d, sub =>
    let a := alpha + (r + 1) * top + tail
    decide (p m + a ≤ target) ||
      cut (l * m) target a d sub (p z + z * (m - z - h)) (z * h) ||
      allTo (fun t => decide (t < low) ||
        tree p l m target low tail z h r t (alpha + t) (d + 1) (sub + p (m - t))) top

def profileCheck (l : ℕ) (p : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then true else
  let m := M - l
  let target := p M - (pairs l - (l - 4))
  allTo (fun b =>
    if b = 1 ∨ l / 2 < b then
      let low := if b = 1 then 0 else 1
      let cap := min (l / 2) (l + 1 - b)
      let tail := b - cap
      allTo (fun y =>
        decide (y < low) || decide (cap * y + tail + p m ≤ target) ||
        if cap = 1 then
          tree p l m target low tail (m - y) 1 0 y y 0 0
        else
          allTo (fun x => decide (x < low) ||
            tree p l m target low tail (m - y) x (cap - 2) x (y + x) 1 (p (m - x))) y) m
    else true) l
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem checkedSucc {f : ℕ → Bool} {m : ℕ} (x : f (m + 1) = true)
    (xs : allTo f m = true) : allTo f (m + 1) = true := by
  rw [allTo, x, xs]; rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles8_45 : allTo (profileCheck 6 p8) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles10_45 : allTo (profileCheck 8 p10) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles12_45 : allTo (profileCheck 10 p12) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel

end Erdos556.Levels
end

-- LevelsBridge
section
namespace Erdos556.Levels

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => prefixSum f d + f (d+1)

def cost (p H : Nat → Nat) (m : Nat) := prefixSum (fun i => p (m-H i))

structure Profile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ l/2 < b
  ceiling : b ≤ l
  cap : c = min (l/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m

variable {p H L : Nat → Nat} {l m E A b c t low : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sumMono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · rw [prefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem levelSum (a : Profile p H L l m E A b c t low) {d : Nat} (hd : d < c+t) :
    d*E ≤ prefixSum L d + cost p H m d := by
  induction d with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have h' := a.levels (i+1) (by omega) hd
    rw [Nat.succ_mul, prefixSum, show cost p H m (i+1) = cost p H m i + p (m-H (i+1)) from rfl]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profilePrune (a : Profile p H L l m E A b c t low)
    {d bound T : Nat} (hd : d < c+t) (ha : A ≤ bound)
    (hc : cut (l*m) T bound d (cost p H m d)
      (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1)) ((m-H 0)*H 1) = true) :
    E+A ≤ T := by
  have r := levelSum a hd
  have u := sumMono L (show d ≤ c+t-1 by omega)
  have v := a.budget
  have w := a.first
  have x := a.twice
  apply cutSound ha _ _ _ hc
  · omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul, Nat.succ_mul]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem tailSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+1+n = c+t) (hstart : c ≤ d+1)
    (hc : tailCheck (l*m) T A (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1))
       ((m-H 0)*H 1) (p (m-1)) n d (cost p H m d) = true) : E+A ≤ T := by
  induction n generalizing d with
  | zero => exact profilePrune a (d := d) (by omega) (Nat.le_refl A) (by simpa [tailCheck] using hc)
  | succ n ih =>
    rw [tailCheck, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact profilePrune a (d := d) (by omega) (Nat.le_refl A) hc
    · have he : cost p H m (d+1) = cost p H m d + p (m-1) := by
        change cost p H m d + p (m-H (d+1)) = _
        rw [a.ones _ hstart (by omega)]
      apply ih (d := d+1) (by omega) (by omega)
      rw [he]; exact hc
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem areaBound (a : Profile p H L l m E A b c t low)
    {d n : Nat} (hd : d+n+1 = c) :
    A ≤ H 0 + prefixSum H d + n * H d + t := by
  induction n generalizing d with
  | zero =>
    have hu : c-1 = d := by omega
    simp only [a.area, hu, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ n ih =>
    have h := ih (d := d+1) (by omega)
    rw [prefixSum] at h
    have r := a.mono d
    have u := Nat.mul_le_mul_left n r
    rw [Nat.succ_mul]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem treeSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+n+1 = c)
    (hc : tree p l m T low t (m-H 0) (H 1) n (H d) (H 0 + prefixSum H d)
      d (cost p H m d) = true) : E+A ≤ T := by
  have hA := areaBound a hd
  have hE := a.outside
  induction n generalizing d with
  | zero =>
    have he : c-1 = d := by omega
    have he' := a.area
    rw [he] at he'
    rw [tree, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · rw [decide_eq_true_eq] at hc; omega
    · rw [← he'] at hc
      exact tailSound a (d := d) (n := t) (by omega) (by omega) hc
  | succ n ih =>
    simp only [tree, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | hc
    · omega
    · exact profilePrune a (d := d) (by omega) hA hc
    · have u := extract hc (a.mono d)
      rw [Bool.or_eq_true, decide_eq_true_eq] at u
      rcases u with u | u
      · have := a.floorH (d+1) (by omega); omega
      · have hd' : (d+1)+n+1 = c := by omega
        apply ih hd' _ (areaBound a hd')
        rw [prefixSum, ← Nat.add_assoc]
        exact u
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profileBound (a : Profile p H L l m E A b c t low) (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hc : profileCheck l p (l+m) = true) :
    E+A ≤ p (l+m) - (pairs l - (l-4)) := by
  simp only [profileCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left] at hc
  have u := extract hc a.ceiling
  simp only [if_pos a.sentinel, ← a.lower, ← a.cap, ← a.tail] at u
  have v := extract u a.size
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at v
  have hb := a.ceiling
  have hcap := a.cap
  have htail := a.tail
  have hsent := a.sentinel
  have hcpos : 1 ≤ c := by omega
  rcases v with (v | v) | v
  · have := a.floorH 0 hcpos; omega
  · have r := areaBound a (d := 0) (n := c-1) (by omega)
    have e : c * H 0 = (c-1)*H 0 + H 0 := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hcpos] using Nat.succ_mul (c-1) (H 0)
    rw [prefixSum] at r
    have := a.outside
    omega
  · split at v
    next he =>
      have h1 := a.ones 1 (by omega) (by omega)
      rw [← h1] at v
      exact treeSound a (d := 0) (n := 0) (by omega) v
    next he =>
      have w := extract v (a.mono 0)
      rw [Bool.or_eq_true, decide_eq_true_eq] at w
      rcases w with w | w
      · have := a.floorH (0+1) (by omega); omega
      · apply treeSound a (d := 1) (n := c-2) (by omega)
        simpa [prefixSum, cost] using w
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem stepBound {q : Nat → Nat} {G : Nat} (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hn : nearCheck l p q (l+m) = true) (hc : profileCheck l p (l+m) = true)
    (branches : G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))) : G ≤ p (l+m) := by
  simp only [nearCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨hq, hu⟩, hall⟩ := hn
  rcases branches with h | h | ⟨u, hum, h⟩ | ⟨H', L', E', A', b', c', t', low', r, h⟩
  · omega
  · omega
  · have e := extract hall hum
    rw [decide_eq_true_eq] at e; omega
  · have e := profileBound r hl hm hc
    omega

def Cases (l m : Nat) (p q : Nat → Nat) (G : Nat) : Prop :=
  G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))

def Reduction (l : Nat) (p q : Nat → Nat) (F : Nat → Nat → Prop) : Prop :=
  (∀ M G, F M G → G ≤ pairs M) ∧
  (∀ m G, 2 ≤ m → l+m ≤ 45 → F (l+m) G →
     (∀ u e, u ≤ m → F u e → e ≤ p u) → Cases l m p q G)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem familyBound {F : Nat → Nat → Prop} {q : Nat → Nat}
    (hl : 6 ≤ l) (hn : allTo (nearCheck l p q) 45 = true)
    (hc : allTo (profileCheck l p) 45 = true) (hr : Reduction l p q F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p M := by
  induction M using Nat.strongRecOn generalizing G with
  | ind M ih =>
    by_cases hs : M < l+2
    · have h := extract hn hm
      simp only [nearCheck, if_pos hs, decide_eq_true_eq] at h
      exact Nat.le_trans (hr.1 M G hg) h
    · let x := M-l
      have he : M = l+x := by omega
      have hmx : l+x ≤ 45 := by omega
      have hx : 2 ≤ x := by omega
      rw [he] at hg ⊢
      apply stepBound hl hx (extract hn hmx) (extract hc hmx)
      exact hr.2 x G hx hmx hg fun u e hu hu' => ih u (by omega) e (by omega) hu'
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family8 {F : Nat → Nat → Prop} (hr : Reduction 6 p8 p6 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p8 M :=
  familyBound (by decide) near8 profiles8_45 hr M G hm hg
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family10 {F : Nat → Nat → Prop} (hr : Reduction 8 p10 p8 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p10 M :=
  familyBound (by decide) near10 profiles10_45 hr M G hm hg
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family12 {F : Nat → Nat → Prop} (hr : Reduction 10 p12 p10 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p12 M :=
  familyBound (by decide) near12 profiles12_45 hr M G hm hg

end Erdos556.Levels
end

-- LevelsGraph
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem hand (U : Finset V) : ∑ x ∈ U, d G U x = 2 * edges G U := by
  unfold edges
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have e := degrees_cut G (insert a U) {a} (by simp)
    have s : insert a U \ {a} = U := by ext x; simp; grind
    have z : d G {a} a = 0 := by simp [d,N]
    rw [s, sum_singleton, z] at e
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bound_edges (U : Finset V) : edges G U ≤ pairs #U := by
  have h : (∑ x ∈ U, d G U x) ≤ ∑ _ ∈ U, (#U - 1) := by
    refine sum_le_sum fun x hx => ?_
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy⟩
  rw [hand,sum_const] at h; change 2 * edges G U ≤ #U * (#U - 1) at h
  unfold pairs
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem cross_bound (A B : Finset V) :
    (∑ x ∈ A, d G B x) ≤ #B * #A := by
  have h : (∑ x ∈ A, d G B x) ≤ ∑ _ ∈ A, #B :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  simpa [Nat.mul_comm] using h

def level (U : Finset V) (a : V → Nat) (i : Nat) := U.filter fun x => i < a x

def retained (G : SimpleGraph V) (a : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ 2 ≤ a x + a y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (a : V → Nat) : DecidableRel (retained G a).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ 2 ≤ a x + a y))

def charge (U : Finset V) (a : V → Nat) (i : Nat) :=
  ∑ x ∈ level U a i, d (retained G a) U x

variable {U : Finset V} {a : V → Nat} {p : Nat → Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem levelSub {i j : Nat} (h : i ≤ j) : level U a j ⊆ level U a i :=
  filter_subset_filter _ (Subset.refl _) |>.trans (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt h (mem_filter.mp hx).2⟩)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem high_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (i : Nat) (hi : 1 ≤ i) :
    edges G U ≤ charge G U a i + p (#U - #(level U a i)) := by
  let Q := level U a i
  have hq : Q ⊆ U := filter_subset ..
  have h := ih _ (sdiff_subset (s:=U) (t:=Q))
  rw [card_sdiff_of_subset hq] at h
  have e : charge G U a i = ∑ x ∈ Q, (d G Q x + d G (U \ Q) x) := by
    refine sum_congr rfl fun x hx => ?_
    rw [← split_d G hq x]
    have hx' : i < a x := (mem_filter.mp hx).2
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter]; change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2, by omega⟩⟩
  rw [sum_add_distrib,hand] at e
  rw [split_edges G hq,e]
  change _ ≤ _ + p (#U - #Q)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem low_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (a : V → Nat) :
    let z := #U - #(level U a 0)
    let h := #(level U a 1)
    let B := p z + z * (#U-z-h)
    edges G U ≤ charge G U a 0 + B ∧
    2 * edges G U ≤ charge G U a 0 + 2*B + z*h := by
  let P := level U a 0
  let R := level U a 1
  let Z := U \ P
  let S := P \ R
  have hp : P ⊆ U := filter_subset ..
  have hr : R ⊆ P := levelSub (by decide)
  have hs : #S = #P - #R := card_sdiff_of_subset hr
  have hz : #Z = #U - #P := card_sdiff_of_subset hp
  have hu : #U - (#U - #P) = #P := by have := card_le_card hp; omega
  have h := ih Z sdiff_subset
  have eq : edges G U = edges G Z + edges G P +
      ((∑ x ∈ R, d G Z x) + ∑ x ∈ S, d G Z x) := by
    rw [split_edges G hp,← sum_union disjoint_sdiff,union_sdiff_of_subset hr]
  have sum0 : charge G U a 0 =
      (∑ x ∈ P, (d G P x + if x ∈ R then d G Z x else 0)) := by
    refine sum_congr rfl fun x hx => ?_
    have hx' : 0 < a x := (mem_filter.mp hx).2
    by_cases hxR : x ∈ R
    · have hx'' : 1 < a x := (mem_filter.mp hxR).2
      rw [if_pos hxR]
      unfold Z
      rw [← split_d G hp x]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega⟩⟩
    · have hx'' : ¬ 1 < a x := fun h' => hxR (mem_filter.mpr ⟨hp hx,h'⟩)
      rw [if_neg hxR,Nat.add_zero]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter,P,level]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      grind
  have eqR : P.filter (· ∈ R) = R := by ext x; simp; exact fun h => hr h
  rw [sum_add_distrib,hand,← sum_filter,eqR] at sum0
  have cs := cross_bound G S Z
  have cr := cross_bound G R Z
  rw [hs] at cs
  change edges G U ≤ charge G U a 0 + (p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) ∧
    2 * edges G U ≤ charge G U a 0 + 2*(p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) + (#U-#P)*#R
  rw [hu,←hz]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem prefix_eq (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∑ i ∈ range n, f i = f 0 + prefixSum f (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.succ_sub_one,Nat.succ_sub_one,prefixSum,add_assoc]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem level_measure (w : V → Nat) {n : Nat} (hn : 1 ≤ n)
    (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x * w x) =
      (∑ x ∈ level U a 0, w x) +
        prefixSum (fun i => ∑ x ∈ level U a i, w x) (n-1) := by
  rw [← prefix_eq (fun i => ∑ x ∈ level U a i, w x) n hn]
  simp only [level,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  have e : (range n).filter (fun i => i < a x) = range (a x) := by
    ext i
    simp only [mem_filter,mem_range]
    have := ha x hx
    omega
  rw [e,sum_const,card_range]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem level_area {n : Nat} (hn : 1 ≤ n) (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x) =
      #(level U a 0) + prefixSum (fun i => #(level U a i)) (n-1) := by
  simpa using (level_measure (fun _ => 1) hn ha)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem tail_area {c t : Nat} (hc : 1 ≤ c)
    (ones : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1) :
    prefixSum (fun i => #(level U a i)) (c+t-1) =
      prefixSum (fun i => #(level U a i)) (c-1) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show c+t.succ-1 = (c+t-1)+1 by omega,prefixSum,ih (by
        intro i h hi; exact ones i h (by omega)),ones _ (by omega) (by omega)]
    omega

def Budget (U : Finset V) (a : V → Nat) (l : Nat) : Prop :=
  (∑ x ∈ U, a x * (d (retained G a) U x + 1)) ≤ l * #U
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem realize {l : Nat} (hl : 6 ≤ l) (heven : l % 2 = 0)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1)
    (budget : Budget G U a l) (ih : ∀ T ⊆ U, edges G T ≤ p #T) :
    ∃ b c t low, Profile p (fun i => #(level U a i)) (charge G U a)
      l #U (edges G U) (∑ x ∈ U, a x) b c t low := by
  obtain ⟨b,hs,hb,hbig,hrest⟩ : ∃ b : Nat, (b = 1 ∨ l/2 < b) ∧ b ≤ l ∧
      (b ≠ 1 → ∃ x ∈ U, a x = b ∧ ∀ y ∈ U, y ≠ x → a y ≤ min (l/2) (l+1-b)) ∧
      (b = 1 → ∀ x ∈ U, a x ≤ l/2) := by
    by_cases ex : ∃ x ∈ U, l/2 < a x
    · obtain ⟨x,hx,h⟩ := ex
      refine ⟨a x,Or.inr h,cap _ hx,fun _ => ⟨x,hx,rfl,?_⟩,by omega⟩
      intro y hy ne
      have := pair y hy x hx ne
      apply le_min <;> omega
    · exact ⟨1,Or.inl rfl,by omega,by simp,fun _ x hx =>
        le_of_not_gt fun h => ex ⟨x,hx,h⟩⟩
  let c := min (l/2) (l+1-b)
  let t := b-c
  have hc : 1 ≤ c := by unfold c; omega
  have hn : 1 ≤ c+t := by omega
  have all : ∀ x ∈ U, a x ≤ c+t := by
    intro x hx
    by_cases he : b = 1
    · have := hrest he x hx; unfold c; omega
    · obtain ⟨y,_,hy,hh⟩ := hbig he
      by_cases heq : x = y
      · subst x; unfold t; omega
      · exact le_trans (hh x hx heq) (Nat.le_add_right ..)
  have tail : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1 := by
    intro i hi hi'
    have he : b ≠ 1 := by unfold t at hi'; omega
    obtain ⟨x,hx,hxa,hother⟩ := hbig he
    have eq : level U a i = {x} := by
      ext y
      simp only [level,mem_filter,mem_singleton]
      constructor
      · intro h
        by_contra ne
        exact not_lt_of_ge (le_trans (hother y h.1 ne) hi) h.2
      · rintro rfl
        exact ⟨hx,by unfold t at hi';omega⟩
    rw [eq,card_singleton]
  have hlow := low_charge G ih a
  refine ⟨b,c,t,if b = 1 then 0 else 1,hs,hb,rfl,rfl,rfl,card_le_card (filter_subset ..),
    fun i => card_le_card (levelSub (Nat.le_succ i)),?_,tail,?_,ih U (Subset.refl _),
    hlow.1,hlow.2,fun i hi _ => high_charge G ih i hi,?_⟩
  · intro i hi
    split
    · omega
    next he =>
      obtain ⟨x,hx,hxa,_⟩ := hbig he
      have ib : i < b := lt_trans (lt_of_lt_of_le hi (min_le_left _ _)) (hs.resolve_left he)
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxa.symm ▸ ib⟩⟩
  · rw [level_area hn all,tail_area hc tail,add_assoc]
  · unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) hn all] at budget
    unfold charge
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem meanSq (f : V → Nat) (S : Finset V) :
    (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ≤ #S * (∑ x ∈ S, f x * f x) := by
  have am (x y : Nat) : x*y+x*y ≤ x*x+y*y := by
    have z := mul_self_nonneg ((x : Int) - y)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (y : Int) x] at z
    simp only [← Int.natCast_mul] at z
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, (f x * f y + f x * f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x * f x + f y * f y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => am _ _
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
  simp only [← mul_sum,← sum_mul] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_local (hf : NoSix G U) (x : V) (hx : x ∈ U) :
    ∑ y ∈ N G U x, d G U y ≤ 2 * d G U x + 2*(#U-1) := by
  let A := N G U x
  let B := U \ insert x A
  obtain ⟨T,ht⟩ := p5_bound G A (five_free hx hf)
  have r : Around G U A B T x := ⟨hx,rfl,rfl,ht,hf⟩
  obtain ⟨_,nv,dj,un⟩ := r.part
  have sz := congrArg Finset.card un
  rw [card_union_of_disjoint dj,card_insert_of_notMem nv] at sz
  have hsub : #(H G A B) ≤ #B := card_le_card (filter_subset ..)
  have hex : #T + excess G A B ≤ #A := by
    have tsub := card_le_card ht.1
    by_cases e : #(H G A B) = 0
    · simp [excess,card_eq_zero.mp e,tsub]
    by_cases e' : #(H G A B) = 1
    · have := r.oneCap e'; omega
    by_cases ex : 0 < excess G A B
    · have := r.manyCap (by omega) ex; omega
    omega
  have cost := r.cost
  change (∑ y ∈ A, d G U y) ≤ 2 * #A + 2*(#U-1)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_quadratic (hf : NoSix G U) :
    4*edges G U*edges G U ≤ 4*#U*edges G U + 2*(#U-1)*#U*#U := by
  have h := sum_le_sum (six_local G hf)
  rw [sum_cross_weighted,sum_add_distrib,← mul_sum,hand,sum_const] at h
  have cs := meanSq (d G U) U
  rw [hand] at cs
  have e := le_trans cs (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_add, Nat.mul_mul_mul_comm] at e
  rw [show 2*2 = (4:Nat) by decide,smul_eq_mul,← Nat.mul_assoc 2 2,show 2*2 = (4:Nat) by decide] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_bound (hf : NoSix G U) (hm : #U ≤ 45) : edges G U ≤ p6 #U := by
  apply baseBound _ _ hm (bound_edges G U)
  have e := six_quadratic G hf
  simp only [Nat.mul_assoc] at e ⊢
  omega

end Erdos556.Levels
end

-- NearComplete
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {a : V → Nat} {p : Nat → Nat} {l : Nat}

structure Shape (G : SimpleGraph V) (U : Finset V) (a : V → Nat) : Prop where
  two : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y → a x = 2
  zero : ∀ x ∈ level U a 1, ∀ y ∈ U, G.Adj x y → a y = 0
  sep : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y →
    ∀ z ∈ U, G.Adj x z → G.Adj y z → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem one_heavy (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) (cnt : #(level U a 1) = 1) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U := by
  obtain ⟨x,hx⟩ := card_eq_one.mp cnt
  have hx' : x ∈ level U a 1 := by simp [hx]
  have xu : x ∈ U := (mem_filter.mp hx').1
  have B : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr xu
  have E := split_edges G B
  have E0 : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using bound_edges G {x})
  rw [E0,sum_singleton] at E
  have R := ih (U \ {x}) sdiff_subset
  rw [card_sdiff_of_subset B,card_singleton] at R
  have cost : ∑ y ∈ U \ {x}, (a y + if G.Adj x y then 1 else 0) ≤
      ∑ _ ∈ U \ {x}, 1 := by
    refine sum_le_sum fun y hy => ?_
    have yu := (mem_sdiff.mp hy).1
    split
    next e => rw [cho.zero x hx' y yu e]
    next _ =>
      have hle : ¬ 1 < a y := fun h =>
        (mem_sdiff.mp hy).2 (hx ▸ (mem_filter.mpr ⟨yu,h⟩ : y ∈ level U a 1))
      omega
  rw [sum_add_distrib,← sum_filter] at cost
  simp only [sum_const,smul_eq_mul,mul_one, card_sdiff_of_subset B,card_singleton] at cost
  have eq := sum_sdiff B (f:=a)
  rw [sum_singleton] at eq
  have := cap _ xu
  have : 0 < #U := card_pos.mpr ⟨_,xu⟩
  change (∑ y ∈ U \ {x}, a y) + d G (U \ {x}) x ≤ #U - 1 at cost
  omega

def isolated (U : Finset V) (a : V → Nat) :=
  (level U a 1).filter fun x => d G U x = 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem isolate_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {I : Finset V} (hi : I ⊆ U) (hz : ∀ x ∈ I, d G U x = 0) :
    edges G U ≤ p (#U-#I) := by
  have e : (∑ x ∈ I, d G U x) = 0 := sum_eq_zero hz
  have split : (∑ x ∈ I, d G U x) =
      ∑ x ∈ I, (d G I x + d G (U \ I) x) :=
    sum_congr rfl fun x _ => split_d G hi x
  rw [sum_add_distrib,hand] at split
  have h := ih _ (sdiff_subset (s:=U) (t:=I))
  rw [card_sdiff_of_subset hi] at h
  rw [split_edges G hi]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem distinct_zeros (cho : Shape G U a) :
    #(level U a 1) ≤ #(U \ level U a 0) + #(isolated G U a) := by
  let D := level U a 1
  let I := isolated G U a
  have hI : I ⊆ D := filter_subset ..
  have sub : (D \ I).biUnion (N G U) ⊆ U \ level U a 0 := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
    obtain ⟨zu,xz⟩ := mem_filter.mp hzx
    have h := cho.zero x (mem_sdiff.mp hx).1 z zu xz
    exact mem_sdiff.mpr ⟨zu,by simp [level,h]⟩
  have disj : (↑(D \ I) : Set V).PairwiseDisjoint (N G U) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' =>
      cho.sep x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy z
        (mem_filter.mp hz).1 (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have b := card_le_card sub
  rw [card_biUnion disj] at b
  have c : (∑ _ ∈ D \ I, 1) ≤ ∑ x ∈ D \ I, #(N G U x) := by
    refine sum_le_sum fun x hx => ?_
    have e : d G U x ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
    exact Nat.one_le_iff_ne_zero.mpr e
  simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset hI] at c
  change #D ≤ _ + #I
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U ∨
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, a x) + u ≤ p u + 2*#U := by
  by_cases cnt : #(level U a 1) = 1
  · exact Or.inl (one_heavy G ih cho cap cnt)
  have card : ∀ x ∈ U, a x ≤ 2 := by
    intro x hx
    by_contra h
    have h1 : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    have pos := card_pos.mpr ⟨x,h1⟩
    obtain ⟨y,hy,hne⟩ := exists_mem_ne (s := level U a 1) (by omega) x
    exact h (cho.two x h1 y hy hne.symm).le
  have A := level_area (by decide : 1 ≤ 2) card
  simp only [Nat.reduceSub,prefixSum,Nat.zero_add] at A
  have zeros := distinct_zeros G cho
  have h0 : level U a 0 ⊆ U := filter_subset ..
  rw [card_sdiff_of_subset h0] at zeros
  have := card_le_card h0
  have sub : isolated G U a ⊆ U :=
    Subset.trans (filter_subset ..) (filter_subset ..)
  have cardI := card_le_card sub
  have E := isolate_delete G ih sub (fun _ hx => (mem_filter.mp hx).2)
  exact Or.inr ⟨#U-#(isolated G U a),Nat.sub_le _ _,by omega⟩

end Erdos556.Levels
end

-- EvenFinite
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))

def Family (n M E : Nat) : Prop :=
  ∃ S : Finset V, #S = M ∧ edges G S = E ∧ ¬ Occurs G S n

def Upper (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ S : Finset V, #S ≤ 45 → ¬ Occurs G S n → edges G S ≤ p #S
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_upper : Upper G 6 p6 := by
  intro S hs h
  refine six_bound G ?_ hs
  intro a ha b hb c hc e he f hf g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  refine h ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga

def Geometry (l : Nat) : Prop :=
  ∀ S C : Finset V, #S ≤ 45 → C ⊆ S → #C = l → 2 ≤ #(S \ C) →
    Occurs G C l → ¬ Occurs G S (l+2) →
    let a := d G C
    let U := S \ C
    (pairs l - (l-4) < edges G C → Shape G U a) ∧
      (edges G C ≤ pairs l - (l-4) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1) ∧ Budget G U a l)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem reduce_graph {l : Nat} {p q : Nat → Nat} (hl : 6 ≤ l)
    (even : l % 2 = 0) (prev : Upper G l q) (geo : Geometry G l) :
    Reduction l p q (Family G (l+2)) := by
  constructor
  · rintro _ _ ⟨S,rfl,rfl,_⟩
    exact bound_edges G S
  intro m E hm hm' hF ih
  obtain ⟨S,hS,rfl,hfree⟩ := hF
  have size := le_trans hS.le hm'
  by_cases hL : Occurs G S l
  · obtain ⟨f,inj,mem,adj⟩ := hL
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i
    have hC : #C = l := by simp [C,card_image_of_injective _ inj]
    have cycle : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
    let U := S \ C
    have hu : #U = m := by rw [show U = S \ C from rfl,card_sdiff_of_subset sub,hC,hS];omega
    have hu' : 2 ≤ #U := by omega
    have hgeo := geo S C size sub hC hu' cycle hfree
    let a := d G C
    have hc : ∀ x ∈ U, a x ≤ l := fun x _ =>
      (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
    have hih : ∀ T ⊆ U, edges G T ≤ p #T := by
      intro T ht
      refine ih _ _ (le_trans (card_le_card ht) hu.le) ⟨T,rfl,rfl,?_⟩
      rintro ⟨v,vi,vm,va⟩
      exact hfree ⟨v,vi,fun i => (mem_sdiff.mp (ht (vm i))).1,va⟩
    have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have e := split_edges G sub
      have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, a x := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [e,r]
    have ec := bound_edges G C
    rw [hC] at ec
    by_cases lo : edges G C ≤ pairs l - (l-4)
    · obtain ⟨pair,budget⟩ := hgeo.2 lo
      obtain ⟨b,c,t,low,profile⟩ := realize G hl even hc pair budget hih
      rw [hu] at profile
      exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,b,c,t,low,profile,by omega⟩))
    · unfold a at eq
      rcases near_delete G hih (hgeo.1 (by omega)) hc with h | ⟨u,um,h⟩
      · rw [hu] at h
        exact Or.inr (Or.inl (by omega))
      · rw [hu] at h um
        exact Or.inr (Or.inr (Or.inl ⟨u,um,by omega⟩))
  · exact Or.inl (by rw [← hS]; exact prev S size hL)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper8 (g6 : Geometry G 6) : Upper G 8 p8 := by
  intro S hs h
  exact family8 (reduce_graph G (by decide) (by decide) (six_upper G) g6)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper10 (g6 : Geometry G 6) (g8 : Geometry G 8) : Upper G 10 p10 := by
  intro S hs h
  exact family10 (reduce_graph G (by decide) (by decide) (upper8 G g6) g8)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper12 (g6 : Geometry G 6) (g8 : Geometry G 8) (g10 : Geometry G 10) :
    Upper G 12 p12 := by
  intro S hs h
  exact family12 (reduce_graph G (by decide) (by decide) (upper10 G g6 g8) g10)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_of_upper {n m : Nat} {p : Nat → Nat}
    (hm : m ≤ 45) (hp : 3*p m < m.choose 2)
    (upper : ∀ (c : Coloring m) (k : Color), Upper (c.colourGraph k) n p) : RamseyCycle n m := by
  intro c
  obtain ⟨k,hk⟩ := exists_colour_above c hp
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have h := upper c k univ (le_trans card.le hm) f
  have eq (v : Vertex m) : d g univ v = g.degree v := by
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change edges g univ ≤ _ at h
  change p m < g.edgeFinset.card at hk
  rw [card] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten_of_geometry
    (geo : ∀ (c : Coloring 37) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8) : RamseyCycle 10 37 :=
  ramsey_of_upper (p:=p10) (by decide) (by decide) fun c k =>
    upper10 _ (geo c k).1 (geo c k).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelve_of_geometry
    (geo : ∀ (c : Coloring 45) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8 ∧ Geometry (c.colourGraph k) 10) : RamseyCycle 12 45 :=
  ramsey_of_upper (p:=p12) (by decide) (by decide) fun c k =>
    upper12 _ (geo c k).1 (geo c k).2.1 (geo c k).2.2

end Erdos556.Levels
end

-- LevelsPair
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {S C : Finset V} {l : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem occurs_nat {w : Nat → V} (hin : ∀ i, i < l → w i ∈ S)
    (hinj : ∀ i j, i < l → j < l → w i = w j → i = j)
    (step : ∀ i, i+1 < l → G.Adj (w i) (w (i+1))) (close : G.Adj (w (l-1)) (w 0)) :
    Occurs G S l := by
  refine ⟨fun i => w i,fun i j e => Fin.ext (hinj i j i.isLt j.isLt e),
    fun i => hin i i.isLt,?_⟩
  intro i
  change G.Adj (w i.val) (w (next i).val)
  have h := i.isLt
  by_cases e : i.val+1 < l
  · rw [next_val_of_lt e]; exact step i e
  · rw [next_val_of_last (by omega),show i.val = l-1 by omega]
    exact close
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem splice {x y : V} {v : Nat → V} {i j : Nat}
    (sub : C ⊆ S) (xc : x ∈ S \ C) (yc : y ∈ S \ C) (xy : x ≠ y)
    (inside : ∀ t, t < l → v t ∈ C)
    (inj : ∀ r s, r < l → s < l → v r = v s → r = s)
    (step : ∀ t, t < l → G.Adj (v t) (v (t+1))) (per : v l = v 0)
    (ij : i < j) (jl : j < l)
    (xi : G.Adj x (v i)) (xj : G.Adj x (v j))
    (yi : G.Adj y (v (i+1))) (yj : G.Adj y (v (j+1))) :
    Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp xc
  obtain ⟨ys,yn⟩ := mem_sdiff.mp yc
  let k := fun t : Nat => if t ≤ i then t else if t ≤ j+1 then i+j+2-t else t-2
  let w := fun t => if t = i+1 then x else if t = j+2 then y else v (k t)
  have lt (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : k t < l := by
    unfold k; split_ifs <;> omega
  have ev (t : Nat) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have ex (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t ∈ C := by
    rw [ev t t1 t2]
    exact inside _ (lt t ht t1 t2)
  have wx : w (i+1) = x := by simp [w]
  have wy : w (j+2) = y := by simp [w,show j+2 ≠ i+1 by omega]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht
    by_cases e : t = i+1
    · rw [e,wx]; exact xs
    by_cases e' : t = j+2
    · rw [e',wy]; exact ys
    exact sub (ex t ht e e')
  · intro r s hr hs h
    have wx' (t : Nat) (ht : t < l+2) (e : w t = x) : t = i+1 := by
      by_contra n
      by_cases n' : t = j+2
      · rw [n',wy] at e; exact xy e.symm
      exact xn (e ▸ ex t ht n n')
    have wy' (t : Nat) (ht : t < l+2) (e : w t = y) : t = j+2 := by
      by_contra n
      by_cases n' : t = i+1
      · rw [n',wx] at e; exact xy e
      exact yn (e ▸ ex t ht n' n)
    by_cases a : r = i+1
    · rw [a,wx] at h; exact a.trans (wx' s hs h.symm).symm
    by_cases b : r = j+2
    · rw [b,wy] at h; exact b.trans (wy' s hs h.symm).symm
    have c : s ≠ i+1 := by intro e; rw [e,wx] at h; exact a (wx' r hr h)
    have d' : s ≠ j+2 := by intro e; rw [e,wy] at h; exact b (wy' r hr h)
    rw [ev _ a b,ev _ c d'] at h
    have hh := inj _ _ (lt r hr a b) (lt s hs c d') h
    unfold k at hh; split_ifs at hh <;> omega
  · intro t ht
    by_cases t0 : t = i
    · rw [t0,wx,ev _ (by omega) (by omega),show k i = i by simp [k]]
      exact xi.symm
    by_cases t1 : t = i+1
    · rw [t1,wx,ev _ (by omega) (by omega),show k (i+1+1) = j by unfold k; split_ifs <;> omega]
      exact xj
    by_cases t2 : t = j+1
    · rw [t2,wy,ev _ (by omega) (by omega),show k (j+1) = i+1 by unfold k; split_ifs <;> omega]
      exact yi.symm
    by_cases t3 : t = j+2
    · rw [t3,wy,ev _ (by omega) (by omega),show k (j+2+1) = j+1 by unfold k; split_ifs <;> omega]
      exact yj
    have h : k t < l := lt t (by omega) t1 t3
    have h' : k (t+1) < l := lt _ ht (by omega) (by omega)
    have adj : k t+1 = k (t+1) ∨ k (t+1)+1 = k t := by
      unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega)]
    rcases adj with e | e
    · rw [← e]; exact step _ h
    · rw [← e]; exact (step _ h').symm
  · rw [ev 0 (by omega) (by omega),show k 0 = 0 by simp [k]]
    by_cases eq : j+1 = l
    · rw [eq,per] at yj
      rw [show l+2-1 = j+2 by omega,wy]
      exact yj
    · rw [ev _ (by omega) (by omega),show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega]
      have hh := step (l-1) (by omega)
      rw [show l-1+1=l by omega,per] at hh
      exact hh
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem occurs_iff_induce (hl : 2 ≤ l) :
    Occurs G C l ↔ cycleGraph l ⊑ G.induce (C : Set V) := by
  constructor
  · rintro ⟨f,inj,mem,adj⟩
    let v := fun i => (⟨f i,mem i⟩ : ↥(C : Set V))
    refine ⟨⟨⟨v,?_⟩,fun {_ _} e => inj (congrArg Subtype.val e)⟩⟩
    intro i j hij
    rcases (cycleGraph_adj_iff_next hl i j).mp hij with rfl|rfl
    · exact (adj j).symm
    · exact adj i
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property,fun i => ?_⟩
    exact f.toHom.map_adj ((cycleGraph_adj_iff_next hl i (next i)).mpr (Or.inr rfl))

variable [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair_cap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (x : V) (hx : x ∈ S \ C) (y : V) (hy : y ∈ S \ C) (xy : x ≠ y) :
    d G C x + d G C y ≤ l+1 := by
  obtain ⟨f,fi,fm,adj⟩ := cycle
  have ni : Function.Injective (@next l) := by
    intro i j eq
    have e := congrArg Fin.val eq
    have i' := i.isLt
    have j' := j.isLt
    apply Fin.ext
    by_cases a : i.val+1 < l
    · rw [next_val_of_lt a] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · rw [next_val_of_last (by omega)] at e; omega
    · rw [next_val_of_last (by omega)] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · omega
  have cnt (g : Fin l → V) (ginj : Function.Injective g) (gm : ∀ i, g i ∈ C) (v : V) :
      d G C v = #(univ.filter fun i => G.Adj v (g i)) := by
    have subg : univ.image g ⊆ C := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact gm i
    have eq : C = univ.image g := (eq_of_subset_of_card_le subg (by
      rw [card_image_of_injective _ ginj,card_univ,Fintype.card_fin,hC])).symm
    unfold d N
    rw [eq,filter_image,card_image_of_injective _ ginj]
  let A := univ.filter fun i => G.Adj x (f i)
  let B := univ.filter fun i => G.Adj y (f (next i))
  have pos : 0 < l := by omega
  let v := fun t : Nat => f ⟨t%l,Nat.mod_lt _ pos⟩
  have no (i : Fin l) (hi : i ∈ A ∩ B) (j : Fin l) (hj : j ∈ A ∩ B) (ij : i < j) :
      False := by
    have e (u : Fin l) : v u.val = f u := by simp [v,Nat.mod_eq_of_lt u.isLt]
    have act (u : Fin l) (h : u ∈ A ∩ B) :
        G.Adj x (v u.val) ∧ G.Adj y (v (u.val+1)) := by
      obtain ⟨hu,hv⟩ := mem_inter.mp h
      rw [e]
      exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (act i hi).1 (act j hj).1 (act i hi).2 (act j hj).2)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      rw [show v t = f ⟨t,ht⟩ from e ⟨t,ht⟩]
      exact adj ⟨t,ht⟩
  have one : #(A ∩ B) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (no i hi j hj h)
    · exact h
    · exact False.elim (no j hj i hi h)
  have h := card_union_add_card_inter A B
  have b := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at b
  rw [cnt f fi fm x,cnt (f ∘ next) (fi.comp ni) (fun _ => fm _) y]
  change #A + #B ≤ l + 1
  omega

end Erdos556.Levels
end

-- EvenCore
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} {l : ℕ} {S C : Finset V} (G : SimpleGraph V)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma ofAdd [NeZero l] (i j : ℕ) : Fin.ofNat l (i+j) = Fin.ofNat l i + Fin.ofNat l j := by
  apply Fin.ext
  change (i+j)%l = (i%l + j%l)%l
  exact Nat.add_mod _ _ _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma ofSucc [NeZero l] (_hl : 2 ≤ l) (i : ℕ) : Fin.ofNat l (i+1) = Fin.ofNat l i + 1 :=
  ofAdd i 1
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma detour [DecidableEq V] [NeZero l] (hl : 2 ≤ l) (sub : C ⊆ S)
    {f : Fin l → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    {x : ℕ → V} {q : ℕ} (pos : 0 < q) (le : q ≤ l)
    (xm : ∀ i, i ≤ q → x i ∈ S \ C)
    (xi : ∀ i j, i ≤ q → j ≤ q → x i = x j → i = j)
    (xe : ∀ i, i < q → G.Adj (x i) (x (i+1)))
    {a : Fin l} (left : G.Adj (x 0) (f a)) (right : G.Adj (x q) (f (a + Fin.ofNat l q))) :
    Occurs G S (l+2) := by
  let w := fun i : ℕ => if i ≤ q then x i else f (a + Fin.ofNat l (i-1))
  have sep (i : ℕ) (hi : i ≤ q) (j : Fin l) : x i ≠ f j :=
    fun h => (mem_sdiff.mp (xm i hi)).2 (h.symm ▸ fm j)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi; unfold w; split
    · exact (mem_sdiff.mp (xm i (by omega))).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold w at eq
    split at eq <;> split at eq
    · exact xi _ _ (by omega) (by omega) eq
    · exact False.elim (sep i (by omega) _ eq)
    · exact False.elim (sep j (by omega) _ eq.symm)
    · have e := congrArg Fin.val (add_left_cancel (fi eq))
      change (i-1)%l = (j-1)%l at e
      have md (s : ℕ) (hs : s ≤ l) : s % l = if s = l then 0 else s := by
        split
        · subst s; exact Nat.mod_self _
        · exact Nat.mod_eq_of_lt (by omega)
      rw [md _ (by omega), md _ (by omega)] at e
      split at e <;> split at e <;> omega
  · intro i hi
    by_cases a1 : i < q
    · simpa [w,show i ≤ q by omega,show i+1 ≤ q by omega] using xe i a1
    by_cases a2 : i = q
    · subst i; simpa [w] using right
    have e := fe (a + Fin.ofNat l (i-1))
    rw [next_eq_add_one hl, add_assoc, ← ofSucc hl, show i-1+1 = i by omega] at e
    simpa [w,show ¬i ≤ q by omega,show ¬i+1 ≤ q by omega] using e
  · simp [w,show ¬ l+1 ≤ q by omega, left.symm]

variable [DecidableEq V] [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma row [NeZero l] (hC : #C = l) {f : Fin l → V}
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (i : ℕ) :
    d G C x = ∑ a : Fin l, if G.Adj x (f (a + Fin.ofNat l i)) then 1 else 0 := by
  let g := fun a : Fin l => f (a + Fin.ofNat l i)
  have gi : Function.Injective g := fun _ _ e => add_right_cancel (fi e)
  classical
  have eq : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · rw [card_image_of_injective _ gi, card_univ, Fintype.card_fin, hC]
  unfold d N
  rw [Finset.card_filter, ← eq, sum_image gi.injOn]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma window [NeZero l] (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x : ℕ → V} {r : ℕ} (le : r ≤ l+1)
    (xm : ∀ i, i < r → x i ∈ S \ C)
    (xi : ∀ i j, i < r → j < r → x i = x j → i = j)
    (xe : ∀ i, i+1 < r → G.Adj (x i) (x (i+1))) :
    (∑ i ∈ range r, d G C (x i)) ≤ l := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have collision (a : Fin l) (i j : ℕ) (ij : i < j) (hj : j < r)
      (u : G.Adj (x i) (f (a+Fin.ofNat l i))) (v : G.Adj (x j) (f (a+Fin.ofNat l j))) : False := by
    apply avoid
    apply detour G hl sub fi fm fe (x:=fun t => x (i+t)) (q:=j-i)
      (by omega) (by omega) _ _ _ (a:=a+Fin.ofNat l i)
    · simpa using u
    · rw [add_assoc, ← ofAdd, show i+(j-i) = j by omega]
      exact v
    · intro t ht; exact xm _ (by omega)
    · intro s t hs ht h; exact Nat.add_left_cancel (xi _ _ (by omega) (by omega) h)
    · intro t ht; exact xe _ (by omega)
  calc
    _ = ∑ i ∈ range r, ∑ a : Fin l, if G.Adj (x i) (f (a+Fin.ofNat l i)) then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => row G hC fi fm _ i
    _ ≤ ∑ _ : Fin l, 1 := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← Finset.card_filter]
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨i1,i2⟩ := mem_filter.mp hi
      obtain ⟨j1,j2⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with e | e | e
      · exact False.elim (collision a i j e (mem_range.mp j1) i2 j2)
      · exact e
      · exact False.elim (collision a j i e (mem_range.mp i1) j2 i2)
    _ = _ := by simp
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma zero_first (w : ℕ → ℕ) (cap : (∑ i ∈ range (l+1), w i) ≤ l)
    (pair : ∀ i, i < l → 2 ≤ w i + w (i+1)) : w 0 = 0 := by
  have e : (∑ _ ∈ range l, 2) ≤ ∑ i ∈ range l, (w i + w (i+1)) :=
    sum_le_sum fun i hi => pair i (mem_range.mp hi)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib] at e
  have e1 := sum_range_succ w l
  have e2 := sum_range_succ' w l
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma sum_list {A : Type} (p : List A) (w : A → ℕ) (y : ℕ → A)
    (hy : ∀ i, (h : i < p.length) → y i = p[i]) :
    (p.map w).sum = ∑ i ∈ range p.length, w (y i) := by
  induction p generalizing y with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ']
    have head : y 0 = a := hy 0 (by simp)
    rw [head, ih (fun i => y (i+1)) (fun i hi => hy (i+1) (by simpa)), Nat.add_comm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma retained_path (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (p : List ↥(S \ C)) (nd : p.Nodup)
    (ch : p.IsChain ((retained G (d G C)).induce (↑(S \ C) : Set V)).Adj) :
    (p.map fun i => d G C i.val).sum ≤ l := by
  let _ : NeZero l := ⟨by omega⟩
  by_cases hp : p = []
  · simp [hp]
  let y := fun i : ℕ => p[i]?.getD (p.head hp)
  have hy (i : ℕ) (h : i < p.length) : y i = p[i] := by
    simp [y, List.getElem?_eq_getElem h]
  let f := fun i => d G C (y i).val
  have step (i : ℕ) (h : i+1 < p.length) :
      G.Adj (y i).val (y (i+1)).val ∧ 2 ≤ f i + f (i+1) := by
    unfold f; rw [hy _ (by omega), hy _ h]
    exact ch.getElem i h
  have bound (s r : ℕ) (sr : s+r ≤ p.length) (len : r ≤ l+1) :
      (∑ i ∈ range r, f (s+i)) ≤ l := by
    refine window G hl hC sub cycle avoid (x:=fun i => (y (s+i)).val) len
      (fun i _ => (y (s+i)).property) ?_ (fun i hi => (step (s+i) (by omega)).1)
    intro i j hi hj eq
    have e : y (s+i) = y (s+j) := Subtype.ext eq
    rw [hy _ (by omega),hy _ (by omega)] at e
    exact Nat.add_left_cancel (nd.getElem_inj_iff.mp e)
  have len : p.length ≤ l+1 := by
    by_contra h
    have z (s : ℕ) (hs : s ≤ 1) : f (s+0) = 0 :=
      zero_first (fun i => f (s+i)) (bound s (l+1) (by omega) le_rfl)
        (fun i hi => (step (s+i) (by omega)).2)
    have a : f 0 = 0 := z 0 (by decide)
    have b : f 1 = 0 := z 1 (by decide)
    have c : 2 ≤ f 0 + f 1 := (step 0 (by omega)).2
    omega
  rw [sum_list p _ y hy]
  simpa [f] using bound 0 p.length (by omega) len
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma degree_in (T : Finset V) (x : ↥T) :
    (G.induce (T : Set V)).degree x = d G T x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  change (∑ y : ↥T, if G.Adj x.val y.val then 1 else 0) = _
  rw [Finset.sum_coe_sort T (fun y => if G.Adj x.val y then 1 else 0)]
  exact (Finset.card_filter (G.Adj x.val) T).symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem charge (hl : 2 ≤ l) (_he : l % 2 = 0) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h

end Erdos556.EvenCore
end

-- OddTwoColourRamsey
section
namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {B R : SimpleGraph V} {D : Finset V}

structure Chunk (B : SimpleGraph V) (D : Finset V) where
  p : List V
  a : V
  b : V
  start : p.head? = some a
  finish : p.getLast? = some b
  first : a ∈ D
  last : b ∈ D
  chain : p.IsChain B.Adj

namespace Chunk
variable (X Y : Chunk B D)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ne : X.p ≠ [] := fun e => by have := X.start; simp [e] at this

def join (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) : Chunk B D where
  p := X.p.reverse ++ z :: Y.p
  a := X.b
  b := Y.b
  start := by rw [List.head?_append_of_ne_nil _ (by simpa using X.ne),
    List.head?_reverse, X.finish]
  finish := by rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons,
    Y.finish]; rfl
  first := X.last
  last := Y.last
  chain := by
    have a : X.p.reverse.IsChain B.Adj := List.isChain_reverse.mpr
      (X.chain.imp fun {_ _} h => h.symm)
    have b := Y.chain.cons (x:=z) (by simpa [Y.start] using v.symm)
    exact a.append b (by simpa [List.getLast?_reverse,X.start] using u)

def End (x : V) := x = X.a ∨ x = X.b

def Apart (E : V → V → Prop) (X Y : Chunk B D) :=
  ∀ x, X.End x → ∀ y, Y.End y → ¬ E x y

def Pure (E : V → V → Prop) (X : Chunk B D) := E X.a X.b

def flat (L : List (Chunk B D)) := L.flatMap Chunk.p
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma flat_perm {A L : List (Chunk B D)} (h : A.Perm L) : (flat A).Perm (flat L) :=
  (h.map Chunk.p).flatten
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma join_perm (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z)
    (L : List (Chunk B D)) :
    (flat (join X Y z u v :: L)).Perm (z :: flat (X :: Y :: L)) := by
  simp only [flat, List.flatMap_cons,join, List.append_assoc,List.cons_append]
  exact List.perm_middle.trans
    (List.Perm.cons z ((List.reverse_perm X.p).append_right _))

end Chunk

open Chunk

def slots (A : List (V × V)) := A.flatMap (fun t => [t.1,t.2])

def See (B : SimpleGraph V) (e : V × V) (x y : V) :=
  (B.Adj x e.1 ∧ B.Adj y e.1) ∨ (B.Adj x e.2 ∧ B.Adj y e.2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma choice3 {e : V × V} {x y z : V}
    (a : See B e x x) (b : See B e y y) (c : See B e z z) :
    See B e x y ∨ See B e x z ∨ See B e y z := by
  unfold See at *
  grind

variable {E : V → V → Prop}

def mixed (E : V → V → Prop) (L : List (Chunk B D)) :=
  (∀ X ∈ L, Pure E X) ∧ ¬ (∃ x, ∀ X ∈ L, E x X.a)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma mixed_perm {L L' : List (Chunk B D)} (p : L.Perm L') (h : mixed E L) : mixed E L' :=
  ⟨fun X hx => h.1 X (p.mem_iff.mpr hx), fun ⟨x,hx⟩ =>
    h.2 ⟨x,fun X hm => hx X (p.mem_iff.mp hm)⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma mergeMixed (eq : Equivalence E) {X Y : Chunk B D} {L : List (Chunk B D)}
    (h : mixed E (X :: Y :: L)) (rel : E X.a Y.a)
    (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) :
    mixed E (X.join Y z u v :: L) := by
  have e : E X.a X.b := h.1 X (by simp)
  have f : E Y.a Y.b := h.1 Y (by simp)
  constructor
  · intro P hp
    rcases List.mem_cons.mp hp with hP|hP
    · subst P
      exact eq.trans (eq.symm e) (eq.trans rel f)
    · exact h.1 _ (by simp [hP])
  · rintro ⟨x,hx⟩
    have a := eq.trans (hx _ (List.mem_cons_self ..)) (eq.symm e)
    apply h.2
    refine ⟨x,?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨a,eq.trans a rel,fun P hm => hx P (List.mem_cons_of_mem _ hm)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma mergeApart {X Y : Chunk B D} {L : List (Chunk B D)}
    (h : (X :: Y :: L).Pairwise (Apart E))
    (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) :
    (X.join Y z u v :: L).Pairwise (Apart E) := by
  simp only [List.pairwise_cons,List.forall_mem_cons] at h ⊢
  refine ⟨?_,h.2.2⟩
  intro P hp x hx y hy
  rcases hx with rfl|rfl
  · exact h.1.2 P hp _ (Or.inr rfl) _ hy
  · exact h.2.1 P hp _ (Or.inr rfl) _ hy
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma extract {A : Type} (Q : A → A → Prop) (L : List A) (h : ¬L.Pairwise Q) :
    ∃ X Y T, L.Perm (X :: Y :: T) ∧ ¬ Q X Y := by
  classical
  induction L with
  | nil => simp at h
  | cons X L ih =>
    by_cases hp : L.Pairwise Q
    · have bad : ¬ ∀ Y ∈ L, Q X Y := fun k => h (List.pairwise_cons.mpr ⟨k,hp⟩)
      push Not at bad
      obtain ⟨Y,m,q⟩ := bad
      exact ⟨X,Y,L.erase Y,.cons _ (List.perm_cons_erase m),q⟩
    · obtain ⟨Y,Z,T,p,q⟩ := ih hp
      exact ⟨Y,Z,X::T, (p.cons X).trans ((List.Perm.swap _ _ _).trans
        ((List.Perm.swap _ _ _).cons Y)),q⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma selectPair (eq : Equivalence E) {L : List (Chunk B D)} (sz : 3 ≤ L.length)
    (inv : mixed E L ∨ L.Pairwise (Apart E)) {e : V × V}
    (see : ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y) :
    ∃ X Y T, L.Perm (X :: Y :: T) ∧ See B e X.a Y.a ∧
      (∀ z u v, mixed E (X.join Y z u v :: T) ∨
        (X.join Y z u v :: T).Pairwise (Apart E)) := by
  by_cases ap : L.Pairwise (Apart E)
  · match L with
    | X :: Y :: Z :: T =>
      have h (P : Chunk B D) := see P.a P.first P.a P.first (eq.refl _)
      have takePair (A F : Chunk B D) (W : List (Chunk B D))
          (p : (X :: Y :: Z :: T).Perm (A :: F :: W)) (s : See B e A.a F.a) :
          ∀ z u v, mixed E (A.join F z u v :: W) ∨
            (A.join F z u v :: W).Pairwise (Apart E) := by
        have sym : ∀ {P Q : Chunk B D}, Apart E P Q → Apart E Q P :=
          fun {_ _} k x hx y hy z => k y hy x hx (eq.symm z)
        exact fun z u v => Or.inr (mergeApart ((p.pairwise_iff sym).mp ap) z u v)
      rcases choice3 (h X) (h Y) (h Z) with a|a|a
      · exact ⟨X,Y,Z::T,.refl _,a,takePair X Y _ (.refl _) a⟩
      · have p := (List.Perm.swap Z Y T).cons X
        exact ⟨X,Z,Y::T,p,a,takePair X Z _ p a⟩
      · have p := (List.Perm.swap Y X (Z::T)).trans ((List.Perm.swap Z X T).cons Y)
        exact ⟨Y,Z,X::T,p,a,takePair Y Z _ p a⟩
    | [] | [_] | [_,_] => simp at sz
  obtain ⟨X,Y,T,p,h⟩ := extract _ _ ap
  have m := mixed_perm p (inv.resolve_right ap)
  have ex : E X.a X.b := m.1 _ (by simp)
  have ey : E Y.a Y.b := m.1 _ (by simp)
  have rel : E X.a Y.a := by
    by_contra n
    apply h
    intro a ha b hb hab
    have ax : E X.a a := ha.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ex)
    have byy : E Y.a b := hb.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ey)
    exact n (eq.trans ax (eq.trans hab (eq.symm byy)))
  exact ⟨X,Y,T,p,see _ X.first _ Y.first rel,fun z u v => Or.inl (mergeMixed eq m rel z u v)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma finalApart (eq : Equivalence E) (X Y : Chunk B D)
    (inv : mixed E [X,Y] ∨ [X,Y].Pairwise (Apart E)) : Apart E X Y := by
  rcases inv with h|h
  · have ex : E X.a X.b := h.1 _ (by simp)
    have ey : E Y.a Y.b := h.1 _ (by simp)
    intro x hx y hy e
    have ax : E X.a x := hx.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ex)
    have byy : E Y.a y := hy.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ey)
    apply h.2
    refine ⟨X.a,?_⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨eq.refl _,eq.trans ax (eq.trans e (eq.symm byy))⟩
  · exact (List.pairwise_cons.mp h).1 Y (by simp)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma cycleOfList {L : List V} {S : Finset V} {x y : V} (nd : L.Nodup)
    (sub : ∀ z ∈ L, z ∈ S) (a : L.head? = some x) (b : L.getLast? = some y)
    (ch : L.IsChain B.Adj) (e : B.Adj y x) : Occurs B S L.length := by
  have pos : 0 < L.length := by cases L <;> simp_all
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at a
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at b
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => sub _ (List.get_mem ..),?_⟩
  intro i
  change B.Adj L[i.val] L[(next i).val]
  by_cases h : i.val+1 < L.length
  · simpa only [next_val_of_lt h] using ch.getElem i.val h
  · have r : (next i).val = 0 := next_val_of_last (by omega)
    have s : i.val = L.length - 1 := by omega
    simpa only [s,r,Option.some.inj a,Option.some.inj b] using e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma complete (eq : Equivalence E) {L : List (Chunk B D)} {A : List (V × V)}
    {S : Finset V} (sz : L.length = A.length + 2)
    (nd : (slots A ++ flat L).Nodup) (sub : ∀ z ∈ slots A ++ flat L, z ∈ S)
    (inv : mixed E L ∨ L.Pairwise (Apart E))
    (see : ∀ e ∈ A, ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ E x y → B.Adj x y) :
    Occurs B S ((flat L).length + A.length) := by
  induction A generalizing L with
  | nil =>
    match L with
    | [X,Y] =>
      have ap := finalApart eq X Y inv
      have u := cross X.b X.last Y.a Y.first (ap _ (.inr rfl) _ (.inl rfl))
      have v := cross Y.b Y.last X.a X.first
        (fun r => ap _ (.inl rfl) _ (.inr rfl) (eq.symm r))
      simp only [slots,List.flatMap_nil,List.nil_append,flat,List.flatMap_cons,
        List.append_nil,List.length_nil,Nat.add_zero] at nd sub ⊢
      exact cycleOfList nd sub (by rw [List.head?_append_of_ne_nil _ X.ne,X.start])
        (by rw [List.getLast?_append_of_ne_nil _ Y.ne,Y.finish])
        (X.chain.append Y.chain (by simpa [X.finish,Y.start] using u)) v
    | [] | [_] | _ :: _ :: _ :: _ => simp at sz
  | cons e A ih =>
    obtain ⟨X,Y,T,p,h,next⟩ := selectPair eq (L:=L) (by simp at sz; omega)
      inv (see e (by simp))
    obtain ⟨z,hz,u,v⟩ : ∃ z ∈ [e.1,e.2], B.Adj X.a z ∧ B.Adj Y.a z := by
      rcases h with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨_,by simp,a,b⟩
      · exact ⟨_,by simp,a,b⟩
    let M := X.join Y z u v :: T
    have pm : (flat M).Perm (z :: flat L) :=
      (join_perm X Y z u v T).trans ((flat_perm p.symm).cons z)
    have pm' := (pm.append_left (slots A)).trans List.perm_middle
    have ss : (z :: (slots A ++ flat L)).Sublist (slots (e :: A) ++ flat L) := by
      simp only [slots,List.flatMap_cons,List.append_assoc]
      exact (List.singleton_sublist.mpr hz).append (List.Sublist.refl _)
    have q : M.length = A.length+2 := by
      have := p.length_eq
      simp only [M,List.length_cons] at this sz ⊢; omega
    have t := ih q (pm'.nodup_iff.mpr (nd.sublist ss))
      (fun x hx => sub x (ss.subset (pm'.mem_iff.mp hx))) (next z u v)
      (fun x hx => see x (List.mem_cons_of_mem _ hx))
    have len := pm.length_eq
    rw [List.length_cons] at len
    rwa [List.length_cons,show (flat L).length + (A.length+1) = (flat M).length + A.length by omega]

variable {S : Finset V} {h : ℕ}

def Chunk.single (B : SimpleGraph V) (D : Finset V) (x : ↥D) : Chunk B D :=
  ⟨[x.val],x.val,x.val,rfl,rfl,x.property,x.property,by simp⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma detached (eq : Equivalence E) {A : List (V × V)} (len : A.length = h)
    (nd : (slots A).Nodup) (sub : ∀ z ∈ slots A, z ∈ S ∧ z ∉ D)
    (inc : D ⊆ S) (big : h+2 ≤ #D)
    (sep : ∃ x ∈ D, ∃ y ∈ D, ¬ E x y)
    (see : ∀ e ∈ A, ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ E x y → B.Adj x y) :
    Occurs B S (2*h+2) := by
  classical
  obtain ⟨x,hx,y,hy,no⟩ := sep
  have mk : ({x,y} : Finset V) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have lim : #({x,y} : Finset V) ≤ h+2 :=
    (card_insert_le x {y}).trans (by simp)
  obtain ⟨U,xy,ud,cu⟩ := exists_subsuperset_card_eq mk lim big
  let f : ↥U → ↥D := fun z => ⟨z.val,ud z.property⟩
  let L := U.attach.toList.map (fun z => Chunk.single B D (f z))
  have flatEq : flat L = U.attach.toList.map (fun z => z.val) := by
    simp [L,flat,Chunk.single,f,List.flatMap_map]
  have cp : (flat L).length = h+2 := by simp [flatEq,cu]
  have md (z : V) : z ∈ flat L ↔ z ∈ U := by simp [flatEq]
  have dL : (flat L).Nodup := by
    rw [flatEq]
    exact (nodup_toList _).map (fun {_ _} e => Subtype.ext e)
  have dz := nd.append dL (fun z hz hm => (sub z hz).2 (ud ((md z).mp hm)))
  have sl : ∀ z ∈ slots A ++ flat L, z ∈ S := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun e => (sub z e).1)
      (fun e => inc (ud ((md z).mp e)))
  have mix : mixed E L := by
    constructor
    · intro X hm
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
      exact eq.refl _
    · rintro ⟨z,hz⟩
      have aux (u : V) (hu : u ∈ U) : E z u :=
        hz (Chunk.single B D (f ⟨u,hu⟩))
          (List.mem_map.mpr ⟨⟨u,hu⟩,by simp,rfl⟩)
      exact no (eq.trans (eq.symm (aux x (xy (by simp)))) (aux y (xy (by simp))))
  have result := complete eq (L:=L) (A:=A) (by simp [L,len,cu]) dz sl (.inl mix) see cross
  rwa [cp,len,show h+2+h = 2*h+2 by omega] at result
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma matching {n : ℕ} {f : Fin n → V} (fi : Function.Injective f)
    (le : 2*h ≤ n) :
    ∃ A : List (V × V), A.length = h ∧ (slots A).Nodup ∧
      (∀ e ∈ A, ∃ i : Fin n, e = (f i, f (next i))) := by
  induction h with
  | zero => exact ⟨[],rfl,by simp [slots],by simp⟩
  | succ h ih =>

    clear ih
    let q : ℕ → V := fun i => f ⟨i%n,Nat.mod_lt _ (by omega)⟩
    have aux (k : ℕ) (hk : 2*k ≤ n) :
        ∃ A : List (V × V), A.length = k ∧ (slots A).Nodup ∧
          (∀ z ∈ slots A, ∃ i < 2*k, z = q i) ∧
          (∀ e ∈ A, ∃ i : Fin n, e = (f i, f (next i))) := by
      induction k with
      | zero => exact ⟨[],rfl,by simp [slots],by simp [slots],by simp⟩
      | succ k ih =>
        obtain ⟨A,l,d,s,t⟩ := ih (by omega)
        have qi (i j : ℕ) (hi : i < n) (hj : j < n) (e : q i = q j) : i = j := by
          have r := congrArg Fin.val (fi e)
          change i%n = j%n at r
          simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using r
        have fr (i : ℕ) (lo : 2*k ≤ i) (hi : i < n) : q i ∉ slots A := by
          intro m
          obtain ⟨j,hj,e⟩ := s _ m
          have := qi i j hi (by omega) e
          omega
        refine ⟨(q (2*k),q (2*k+1)) :: A,by simp [l],?_,?_,?_⟩
        · have ne : q (2*k) ≠ q (2*k+1) :=
            fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (qi _ _ (by omega) (by omega) e)
          exact List.nodup_cons.mpr ⟨fun t => (List.mem_cons.mp t).elim ne (fr _ le_rfl (by omega)),
            List.nodup_cons.mpr ⟨fr _ (by omega) (by omega),d⟩⟩
        · intro z hz
          change z ∈ q (2*k) :: q (2*k+1) :: slots A at hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl|rfl|m
          · exact ⟨_,by omega,rfl⟩
          · exact ⟨_,by omega,rfl⟩
          obtain ⟨i,hi,e⟩ := s _ m
          exact ⟨i,by omega,e⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl|m
          · refine ⟨⟨2*k,by omega⟩,?_⟩
            have u : q (2*k) = f ⟨2*k,by omega⟩ :=
              congrArg f (Fin.ext (Nat.mod_eq_of_lt (by omega)))
            rw [u]; rfl
          exact t e m
    obtain ⟨A,a,b,_,d⟩ := aux _ le
    exact ⟨A,a,b,d⟩

def PathOn (R : SimpleGraph V) (D : Finset V) (x y : V) (P : List V) :=
  P.Nodup ∧ (∀ z ∈ P, z ∈ D) ∧ P.IsChain R.Adj ∧ P.head? = some x ∧ P.getLast? = some y

def restricted (R : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ x ∈ D ∧ y ∈ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma connectedPath {x y : V} (hx : x ∈ D) (h : (restricted R D).Reachable x y) :
    ∃ P, PathOn R D x y P := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  refine ⟨p.support,hp.support_nodup,?_,p.isChain_adj_support.imp (fun {_ _} e => e.1),
    by rw [List.head?_eq_some_head p.support_ne_nil,p.head_support],
    by rw [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]⟩
  clear hp h
  induction p with
  | nil => simpa
  | cons e p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx
    · exact ih e.2.2 z m

structure Ring (R : SimpleGraph V) (S D : Finset V) (n : ℕ) (f : Fin n → V) : Prop where
  low : 2 ≤ n
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  out : ∀ i, f i ∉ D
  sub : D ⊆ S
  step : ∀ i, R.Adj (f i) (f (next i))
  longest : ∀ t, Occurs R S t → t ≤ n

variable {n : ℕ} {f : Fin n → V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma arc [NeZero n] (F : Ring R S D n f) (a : Fin n) (q : ℕ) (le : q < n)
    {P : List V} {x y : V} (p : PathOn R D x y P)
    (start : R.Adj (f (a + Fin.ofNat n q)) x) (endp : R.Adj y (f a)) :
    q+1+P.length ≤ n := by
  let g := fun i : Fin (q+1) => f (a+Fin.ofNat n i.val)
  let L := List.ofFn g
  have nl : L.length = q+1 := List.length_ofFn
  have iL : L.Nodup := by
    refine List.nodup_ofFn.mpr (fun i j eq => Fin.ext ?_)
    have e := congrArg Fin.val (add_left_cancel (F.inj eq))
    change i.val % n = j.val % n at e
    simpa [Nat.mod_eq_of_lt (show i.val < n by omega),
      Nat.mod_eq_of_lt (show j.val < n by omega)] using e
  have lmem : ∀ z ∈ L, z ∈ S ∧ z ∉ D := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨F.mem _,F.out _⟩
  have cL : L.IsChain R.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have e := F.step (a+Fin.ofNat n i)
    rw [next_eq_add_one F.low,add_assoc, ← EvenCore.ofSucc F.low] at e
    exact e
  have hL : L.head? = some (f a) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega), List.getElem_ofFn]
    change some (f (a+0)) = _
    simp
  have tL : L.getLast? = some (f (a+Fin.ofNat n q)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),List.getElem_ofFn]
    change some (f (a+Fin.ofNat n (L.length-1))) = _
    simp [nl]
  have non : P ≠ [] := fun e => by have := p.2.2.2.1; simp [e] at this
  have path := cL.append p.2.2.1 (by simpa [tL,p.2.2.2.1] using start)
  have nd := iL.append p.1 (fun z hz hm => (lmem z hz).2 (p.2.1 z hm))
  have e := cycleOfList (S:=S) nd (fun z hz =>
      (List.mem_append.mp hz).elim (fun m => (lmem z m).1) (fun m => F.sub (p.2.1 z m)))
      (by rw [List.head?_append_of_ne_nil _ (by intro a; simp [a] at nl),hL])
      (by rw [List.getLast?_append_of_ne_nil _ non,p.2.2.2.2]) path endp
  simpa only [List.length_append,nl] using F.longest _ e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma noBridge (F : Ring R S D n f) (i : Fin n) {x y : V} (hx : x ∈ D)
    (h : (restricted R D).Reachable x y)
    (a : R.Adj (f i) x) (b : R.Adj (f (next i)) y) : False := by
  have low := F.low
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨P,p⟩ := connectedPath hx h
  have e : next i + Fin.ofNat n (n-1) = i := by
    rw [next_eq_add_one low, add_assoc, add_comm (1 : Fin n), ← EvenCore.ofSucc low,
      Nat.sub_add_cancel (by omega),Fin.ofNat_self,add_zero]
  have t := arc F (next i) (n-1) (by omega) p (by rw [e]; exact a) b.symm
  have l : P ≠ [] := fun eq => by have := p.2.2.2.1; simp [eq] at this
  have := List.length_pos_of_ne_nil l
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma common (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (i : Fin n) (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D)
    (h : (restricted R D).Reachable x y) : See B (f i, f (next i)) x y := by
  have col (j : Fin n) (z : V) (hz : z ∈ D) :=
    pal _ (F.sub hz) _ (F.mem j) (fun e => F.out j (e ▸ hz))
  have u := noBridge F i hx h
  have v := noBridge F i hy h.symm
  have w := noBridge F i hx (.refl _)
  have t := noBridge F i hy (.refl _)
  rcases col i x hx with rx | bx
  · exact Or.inr ⟨(col _ x hx).resolve_left (fun a => w rx.symm a.symm),
      (col _ y hy).resolve_left (fun a => u rx.symm a.symm)⟩
  rcases col i y hy with ry | byy
  · exact Or.inr ⟨(col _ x hx).resolve_left (fun a => v ry.symm a.symm),
      (col _ y hy).resolve_left (fun a => t ry.symm a.symm)⟩
  exact Or.inl ⟨bx,byy⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem disconnected (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (big : n/2 + 2 ≤ #D)
    (sep : ∃ x ∈ D, ∃ y ∈ D, ¬(restricted R D).Reachable x y) :
    Occurs B S (2*(n/2)+2) := by
  let H := restricted R D
  obtain ⟨A,len,nd,ed⟩ := matching F.inj (show 2*(n/2) ≤ n by omega)
  have eq : Equivalence H.Reachable := ⟨fun _ => .rfl, fun h => h.symm, fun h t => h.trans t⟩
  refine detached eq len nd ?_ F.sub big sep ?_ ?_
  · intro z hz
    obtain ⟨e,he,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,rfl⟩ := ed e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨F.mem _,F.out _⟩
  · intro e he
    obtain ⟨i,rfl⟩ := ed e he
    exact common F pal i
  · intro x hx y hy ne
    have xy : x ≠ y := fun e => ne (e ▸ .rfl)
    exact (pal _ (F.sub hx) _ (F.sub hy) xy).resolve_left
      (fun r => ne (SimpleGraph.Adj.reachable (G:=H) (show H.Adj x y from ⟨r,hx,hy⟩)))

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma alternating {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y)
    {P : List V} {x y : V} (nd : P.Nodup)
    (mem : ∀ z ∈ P, z ∈ S) (start : P.head? = some x) (finish : P.getLast? = some y)
    (chain : P.IsChain B.Adj) (xd : x ∈ D) (yd : y ∈ D)
    (t : ℕ) (ha : t+1 ≤ #(A \ P.toFinset)) (hd : t ≤ #(D \ P.toFinset)) :
    Occurs B S (P.length + 2*t + 1) := by
  induction t generalizing P y with
  | zero =>
    obtain ⟨a,am⟩ := Finset.card_pos.mp ha
    obtain ⟨a1,a2⟩ := mem_sdiff.mp am
    have ne : P ≠ [] := fun e => by simp [e] at start
    have f : a ∉ P := by simpa using a2
    have path : (a :: P).IsChain B.Adj := chain.cons (by
      simpa [start] using (complete _ xd _ a1).symm)
    have last : (a :: P).getLast? = some y := by simp [List.getLast?_cons,finish]
    have h := cycleOfList (S:=S) (List.nodup_cons.mpr ⟨f,nd⟩)
      (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ sub a1) (fun m => mem _ m))
      rfl last path (complete _ yd _ a1)
    simpa using h
  | succ t ih =>
    obtain ⟨a,am⟩ := card_pos.mp (show 0 < #(A \ P.toFinset) by omega)
    obtain ⟨z,zm⟩ := card_pos.mp (show 0 < #(D \ P.toFinset) by omega)
    obtain ⟨a1,a2⟩ := mem_sdiff.mp am
    obtain ⟨z1,z2⟩ := mem_sdiff.mp zm
    have za : z ≠ a := (complete _ z1 _ a1).ne
    let Q := P ++ [a,z]
    have nq : Q.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd,by simp [Ne.symm za],?_⟩
      simp only [List.mem_toFinset] at a2 z2
      simp; grind
    have mq : ∀ v ∈ Q, v ∈ S := by
      intro v m
      rcases List.mem_append.mp m with m | m
      · exact mem _ m
      simp at m; rcases m with rfl|rfl
      · exact sub a1
      · exact ds z1
    have bq : Q.head? = some x := by simp [Q,List.head?_append,start]
    have eq : Q.getLast? = some z := by simp [Q]
    have cq : Q.IsChain B.Adj := chain.append
      (by simp [(complete _ z1 _ a1).symm]) (by simpa [finish] using complete _ yd _ a1)
    have ua : A \ Q.toFinset = (A \ P.toFinset).erase a := by
      have dz := Finset.disjoint_left.mp dis
      ext v; simp only [Q,mem_sdiff,List.mem_toFinset,List.mem_append,List.mem_cons,
        List.not_mem_nil,mem_erase]; grind
    have uz : D \ Q.toFinset = (D \ P.toFinset).erase z := by
      have dz := Finset.disjoint_left.mp dis
      ext v; simp only [Q,mem_sdiff,List.mem_toFinset,List.mem_append,List.mem_cons,
        List.not_mem_nil,mem_erase]; grind
    have h := ih nq mq bq eq cq z1 (by rw [ua,card_erase_of_mem am]; omega)
      (by rw [uz,card_erase_of_mem zm]; omega)
    rwa [show P.length + 2*(t+1) + 1 = Q.length + 2*t + 1 by simp [Q]; omega]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma biclique {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y) (ha : h+1 ≤ #A) (hd : h+1 ≤ #D) :
    Occurs B S (2*h+2) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
  have out : x ∉ A := fun m => Finset.disjoint_left.mp dis m hx
  have e := alternating sub ds dis complete (P:=[x]) (by simp)
    (by simpa using ds hx) rfl rfl (by simp) hx hx h
    (by simpa [sdiff_singleton_eq_erase,erase_eq_of_notMem out] using ha)
    (by simp [sdiff_singleton_eq_erase,card_erase_of_mem hx]; omega)
  rwa [show 2*h+2 = [x].length+2*h+1 by simp; omega]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma twoBlue {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y) (ha : h ≤ #A) (hd : h+2 ≤ #D) (hp : 1 ≤ h)
    {x y z : V} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (ne : x ≠ z) (u : B.Adj x y) (v : B.Adj y z) :
    Occurs B S (2*h+2) := by
  let P := [x,y,z]
  have nd : P.Nodup := by simp [P,u.ne,v.ne,ne]
  have pd : P.toFinset ⊆ D := by simp [P];exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have pa : A \ P.toFinset = A := sdiff_eq_self_of_disjoint (dis.mono_right pd)
  have e := alternating sub ds dis complete nd
    (fun _ m => ds (pd (List.mem_toFinset.mpr m))) rfl rfl (by simp [P,u,v]) hx hz (h-1)
    (by rw [pa];omega)
    (by rw [card_sdiff_of_subset pd,List.toFinset_card_of_nodup nd]; simp [P];omega)
  rwa [show 2*h+2 = P.length+2*(h-1)+1 by simp [P]; omega]

def Thin (R : SimpleGraph V) (D : Finset V) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → ¬ R.Adj x y → ¬ R.Adj x z → y = z
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma redPath {D : Finset V} {h : ℕ} (th : Thin R D) (len : 3 ≤ h) (big : h+2 ≤ #D)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    ∃ P, PathOn R D x y P ∧ P.length = h := by
  classical
  have step : ∃ z ∈ D, z ≠ x ∧ z ≠ y ∧ R.Adj x z ∧ R.Adj y z := by
    let W := (D.erase x).erase y
    have wy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    have low : 3 ≤ #W := by unfold W; rw [card_erase_of_mem wy,card_erase_of_mem hx]; omega
    let A := W.filter (fun z => ¬ R.Adj x z)
    let B := W.filter (fun z => ¬ R.Adj y z)
    have ex (z : V) (hz : z ∈ W) : z ∈ D ∧ z ≠ x ∧ z ≠ y := by
      simp only [W,mem_erase] at hz; exact ⟨hz.2.2,hz.2.1,hz.1⟩
    have one (v : V) (hv : v ∈ D) (a : ∀ z ∈ W, z ≠ v) :
        #(W.filter fun z => ¬ R.Adj v z) ≤ 1 := by
      apply card_le_one.mpr
      intro r hr s hs
      obtain ⟨ar,nr⟩ := mem_filter.mp hr
      obtain ⟨as',ns⟩ := mem_filter.mp hs
      exact th v hv _ (ex _ ar).1 _ (ex _ as').1 (a _ ar).symm (a _ as').symm nr ns
    have a : #A ≤ 1 := one _ hx (fun _ u => (ex _ u).2.1)
    have b : #B ≤ 1 := one _ hy (fun _ u => (ex _ u).2.2)
    have c := card_union_le A B
    obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card (show #(A ∪ B) < #W by omega)
    have m := ex _ hz
    simp [A,B,hz] at no
    exact ⟨z,m.1,m.2.1,m.2.2,no⟩
  obtain ⟨z,hz,nx,ny,xz,yz⟩ := step
  by_cases e : h = 3
  · exact ⟨[x,z,y],⟨by simp [nx.symm,ne,ny],by simp [hx,hz,hy],by simp [xz,yz.symm],
      rfl,rfl⟩,e.symm⟩
  have th' : Thin R (D.erase x) := fun a ha b hb c hc =>
    th a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  obtain ⟨P,⟨dp,mp,cp,s,t⟩,sz⟩ :=
    redPath (D:=D.erase x) (h:=h-1) th' (by omega) (by rw [card_erase_of_mem hx];omega)
      (mem_erase.mpr ⟨nx,hz⟩) (mem_erase.mpr ⟨ne.symm,hy⟩) ny
  have np : x ∉ P := fun m => notMem_erase _ _ (mp x m)
  refine ⟨x::P,⟨List.nodup_cons.mpr ⟨np,dp⟩,?_,cp.cons (by simpa [s] using xz),rfl,
    by simp [List.getLast?_cons,t]⟩,by simp [sz];omega⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|m
  · exact hx
  · exact mem_of_mem_erase (mp _ m)
termination_by h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma oppositeArcs (F : Ring R S D n f) (th : Thin R D) (big : n/2+2 ≤ #D)
    (extra : 5 ≤ #D) (ev : n % 2 = 0) {i j : Fin n} (ij : i ≠ j)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y)
    (a : R.Adj (f i) x) (b : R.Adj (f j) y) : False := by
  have low := F.low
  let _ : NeZero n := ⟨by omega⟩
  have bound (u v : Fin n) (_uv : u ≠ v) {z w : V} (zm : z ∈ D) (wm : w ∈ D)
      (zw : z ≠ w) (uz : R.Adj (f u) z) (vw : R.Adj (f v) w) :
      (u-v).val < n/2 := by
    obtain ⟨P,p,s⟩ := redPath (h:=max 3 (n/2)) th (by omega) (by omega) zm wm zw
    have r : v + Fin.ofNat n (u-v).val = u := by
      have e : Fin.ofNat n (u-v).val = u-v :=
        Fin.ext (Nat.mod_eq_of_lt (u-v).isLt)
      rw [e, add_comm,sub_add_cancel]
    have e := arc F v (u-v).val (u-v).isLt p (by rw [r];exact uz) vw.symm
    omega
  have p := bound i j ij hx hy ne a b
  have q := bound j i ij.symm hy hx ne.symm b a
  have e : i-j+(j-i) = 0 := by rw [add_comm,← add_sub_assoc,sub_add_cancel,sub_self]
  have t := congrArg Fin.val e
  rw [Fin.val_add_eq_of_add_lt (by omega)] at t
  have z : (i-j).val = 0 := Nat.eq_zero_of_add_eq_zero_right t
  exact ij (sub_eq_zero.mp (Fin.ext z))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma extend (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (big : n/2+2 ≤ #D) (extra : 5 ≤ #D) (low : 3 ≤ n) :
    Occurs B S (2*(n/2)+2) := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  by_cases sep : ∃ x ∈ D, ∃ y ∈ D, ¬(restricted R D).Reachable x y
  · exact disconnected F pal big sep
  have linked (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D) :
      (restricted R D).Reachable x y := Classical.byContradiction
        (fun h => sep ⟨x,hx,y,hy,h⟩)
  let J := univ.filter (fun i => ∀ x ∈ D, B.Adj x (f i))
  have nextJ (i : Fin n) (hi : i ∉ J) : next i ∈ J := by
    simp only [J,mem_filter,mem_univ,true_and] at hi ⊢
    push Not at hi
    obtain ⟨x,hx,nb⟩ := hi
    intro y hy
    exact (common F pal i x hx y hy (linked x hx y hy)).elim
      (fun h => False.elim (nb h.1)) (fun h => h.2)
  have size : n ≤ 2 * #J := by
    have step : (univ \ J).image next ⊆ J := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact nextJ _ (mem_sdiff.mp hi).2
    have inj : Function.Injective (@next n) := by
      intro i j e
      rw [next_eq_add_one F.low,next_eq_add_one F.low] at e
      exact add_right_cancel e
    have a := card_le_card step
    rw [card_image_of_injective _ inj] at a
    have b := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at b
    omega
  let A := J.image f
  have sub : A ⊆ S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact F.mem i
  have dis : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact F.out i
  have see : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2 x hx
  have ca : #A = #J := card_image_of_injective _ F.inj
  by_cases high : n/2 + 1 ≤ #A
  · exact biclique sub F.sub dis see high (by omega)
  have ev : n % 2 = 0 := by omega
  by_cases thin : Thin R D
  · obtain ⟨i,x,hx,red⟩ : ∃ i, ∃ x ∈ D, R.Adj (f i) x := by
      by_contra! absent
      have eq : J = univ := by
        ext i; simp only [J,mem_filter,mem_univ,true_and,iff_true]
        intro x hx
        exact (pal _ (F.sub hx) _ (F.mem i) (fun e => F.out i (e ▸ hx))).resolve_left
          (fun e => absent i x hx e.symm)
      rw [eq,card_univ,Fintype.card_fin] at ca; omega
    let A' := (univ.erase i).image f
    have inc : A' ⊆ S := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact F.mem j
    have dis' : Disjoint A' (D.erase x) := by
      apply Finset.disjoint_left.mpr
      intro v hv hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact F.out j (mem_of_mem_erase hz)
    have ha : n/2+1 ≤ #A' := by
      unfold A'; rw [card_image_of_injective _ F.inj,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin]; omega
    refine biclique inc ((erase_subset ..).trans F.sub) dis' ?_ ha
      (by rw [card_erase_of_mem hx];omega)
    intro y hy z hz
    obtain ⟨yne,ym⟩ := mem_erase.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (pal _ (F.sub ym) _ (F.mem j) (fun e => F.out j (e ▸ ym))).resolve_left
      (fun e => oppositeArcs F thin big extra ev (mem_erase.mp hj).1.symm hx ym yne.symm red e.symm)
  unfold Thin at thin
  push Not at thin
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,nr,ns,yz⟩ := thin
  exact twoBlue sub F.sub dis see (by omega) big (by omega) hy hx hz yz
    ((pal _ (F.sub hx) _ (F.sub hy) xy).resolve_left nr).symm
    ((pal _ (F.sub hx) _ (F.sub hz) xz).resolve_left ns)

end Erdos556.Repair.TwoColour

namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {R B : SimpleGraph V} {n : ℕ} {S : Finset V}

def Tour (R : SimpleGraph V) (S : Finset V) (n : ℕ) (f : Fin n → V) :=
  Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, R.Adj (f i) (f (next i))

variable {f : Fin n → V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma rotated [NeZero n] (hl : 2 ≤ n) (t : Tour R S n f) (a : Fin n) :
    Tour R S n (fun i => f (a+i)) := by
  refine ⟨fun _ _ e => add_left_cancel (t.1 e),fun i => t.2.1 _,fun i => ?_⟩
  have h := t.2.2 (a+i)
  rw [next_eq_add_one hl, add_assoc, ← next_eq_add_one hl] at h
  exact h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma indexed [NeZero n] (t : Tour R S n f)
    (w : ℕ → ℕ) {m : ℕ} (inside : ∀ i, i < m → w i < n)
    (inj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (step : ∀ i, i+1 < m → B.Adj (f (Fin.ofNat n (w i))) (f (Fin.ofNat n (w (i+1)))))
    (close : B.Adj (f (Fin.ofNat n (w (m-1)))) (f (Fin.ofNat n (w 0)))) :
    Occurs B S m := by
  refine occurs_nat B (w:=fun i => f (Fin.ofNat n (w i))) (fun _ _ => t.2.1 _) ?_ step close
  intro i j hi hj e
  have a := congrArg Fin.val (t.1 e)
  change w i % n = w j % n at a
  rw [Nat.mod_eq_of_lt (inside i hi),Nat.mod_eq_of_lt (inside j hj)] at a
  exact inj _ _ hi hj a
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma unit [NeZero n] (hl : 2 ≤ n) (t : Tour R S n f) (i : ℕ) :
    R.Adj (f (Fin.ofNat n i)) (f (Fin.ofNat n (i+1))) := by
  rw [EvenCore.ofSucc hl,← next_eq_add_one hl]
  exact t.2.2 _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma forced [NeZero n] {d : ℕ} (t : Tour R S n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (lo : 2 ≤ d) (hi : d < n)
    (no : ¬ Occurs R S (n-d+1)) (a : Fin n) : B.Adj (f a) (f (a+Fin.ofNat n d)) := by
  have nz : a ≠ a+Fin.ofNat n d := by
    intro e
    have k := congrArg Fin.val (add_left_cancel ((add_zero a).trans e))
    change 0 = d % n at k
    rw [Nat.mod_eq_of_lt hi] at k
    omega
  refine (pal _ (t.2.1 _) _ (t.2.1 _) (t.1.ne nz)).resolve_left ?_
  intro bad
  have h := rotated (by omega) t (a+Fin.ofNat n d)
  apply no
  refine indexed h (fun i => i) (fun i hi => by omega)
    (fun _ _ _ _ e => e) (fun i _ => unit (by omega) h i) ?_
  have e' : a + Fin.ofNat n d + Fin.ofNat n (n-d) = a := by
    rw [add_assoc,← EvenCore.ofAdd,show d+(n-d)=n by omega,Fin.ofNat_self,add_zero]
  change R.Adj (f (a + Fin.ofNat n d + Fin.ofNat n (n-d+1-1)))
    (f (a+Fin.ofNat n d + 0))
  rw [Nat.add_sub_cancel,e',add_zero]
  exact bad
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
lemma doubled [NeZero n] (t : Tour R S n f) (odd : n%2 = 1)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2))) (a : Fin n) :
    Tour B S n (fun i => f (a + Fin.ofNat n (2*i.val))) := by
  have mod2 (i : Fin n) : (2*i.val)%n = if 2*i.val < n then 2*i.val else 2*i.val-n := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,fun _ => t.2.1 _,?_⟩
  · intro i j eq
    have e := congrArg Fin.val (add_left_cancel (t.1 eq))
    change (2*i.val)%n = (2*j.val)%n at e
    rw [mod2, mod2] at e
    apply Fin.ext
    split_ifs at e <;> omega
  · intro i
    have u := two (a+Fin.ofNat n (2*i.val))
    rw [add_assoc, ← EvenCore.ofAdd,show 2*i.val+2=2*(i.val+1) by omega] at u
    dsimp only
    by_cases h : i.val+1 < n
    · rw [next_val_of_lt h];exact u
    · rw [next_val_of_last (by omega)]
      rw [show i.val+1=n by omega,show 2*n=n+n by omega,EvenCore.ofAdd,
        Fin.ofNat_self,add_zero] at u
      exact u
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma reroute [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (three : R.Adj (f 0) (f (Fin.ofNat n 3)))
    (four : R.Adj (f (Fin.ofNat n 1)) (f (Fin.ofNat n 5))) :
    Occurs R S (n-1) := by
  let w := fun i : ℕ => if i = 0 then 0 else if i < 4 then 4-i else i+1
  refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
    (fun i j hi hj e => by unfold w at e; split_ifs at e <;> omega) ?_ ?_
  · intro i hi
    by_cases e : i = 0
    · subst i; exact three
    by_cases d : i < 3
    · have u := (unit (by omega) t (4-(i+1))).symm
      rw [show 4-(i+1)+1=4-i by omega] at u
      simpa [w,e,show i<4 by omega, show i+1<4 by omega] using u
    by_cases a : i = 3
    · subst i; exact four
    have u := unit (by omega) t (i+1)
    simpa [w,e,show ¬i<4 by omega, show ¬i+1<4 by omega] using u
  · have u := unit (by omega) t (n-1)
    rw [Nat.sub_add_cancel (by omega),Fin.ofNat_self] at u
    have z : w (n-1-1) = n-1 := by unfold w; split_ifs <;> omega
    rw [z];exact u
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma threeForced [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (nor : ¬ Occurs R S (n-1)) (nob : ¬ Occurs B S (n-1))
    (even : n % 2 = 0 → ¬ Occurs R S (n-2))
    (a : Fin n) : B.Adj (f a) (f (a+Fin.ofNat n 3)) := by
  by_cases e : n%2 = 0
  · exact forced t pal (by decide : 2 ≤ 3) (by omega)
      (by rw [show n-3+1=n-2 by omega];exact even e) _
  have d := doubled t (by omega) two (a+Fin.ofNat n 1)
  have four := forced d (B:=R) (fun x hx y hy e => (pal x hx y hy e).symm)
    (by decide : 2 ≤ 2) (by omega) (by rw [show n-2+1=n-1 by omega];exact nob) 0
  have fm : (Fin.ofNat n 2).val = 2 := Nat.mod_eq_of_lt (by omega)
  simp only [Fin.val_zero,Nat.mul_zero,zero_add,fm] at four
  have four' : R.Adj (f (a+Fin.ofNat n 1)) (f (a+Fin.ofNat n 5)) := by
    change R.Adj (f (a+Fin.ofNat n 1+0)) (f (a+Fin.ofNat n 1+Fin.ofNat n 4)) at four
    rw [add_zero,add_assoc,← EvenCore.ofAdd] at four
    exact four
  have ne : a ≠ a+Fin.ofNat n 3 := by
    intro q
    have u := congrArg Fin.val (add_left_cancel ((add_zero a).trans q))
    change 0 = 3 % n at u
    rw [Nat.mod_eq_of_lt (by omega)] at u
    contradiction
  refine (pal _ (t.2.1 _) _ (t.2.1 _) (t.1.ne ne)).resolve_left (fun q => nor ?_)
  apply reroute hl (rotated (by omega) t a) _ four'
  simpa using q

def Close (n i j : ℕ) :=
  i+2=j ∨ i+2=j+n ∨ i+3=j ∨ i+3=j+n ∨
  j+2=i ∨ j+2=i+n ∨ j+3=i ∨ j+3=i+n
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma viaChord [NeZero n]
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (three : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 3)))
    {i j : ℕ} (h : Close n i j) :
    B.Adj (f (Fin.ofNat n i)) (f (Fin.ofNat n j)) := by
  have edge (s t d : ℕ) (hd : d = 2 ∨ d = 3) (st : s+d = t ∨ s+d = t+n) :
      B.Adj (f (Fin.ofNat n s)) (f (Fin.ofNat n t)) := by
    have e : Fin.ofNat n s + Fin.ofNat n d = Fin.ofNat n t := by
      rw [← EvenCore.ofAdd]
      rcases st with e|e
      · rw [e]
      · rw [e,EvenCore.ofAdd,Fin.ofNat_self,add_zero]
    rw [←e]
    rcases hd with rfl|rfl
    · exact two _
    · exact three _
  rcases h with a|a|a|a|a|a|a|a
  · exact edge i j 2 (.inl rfl) (.inl a)
  · exact edge i j 2 (.inl rfl) (.inr a)
  · exact edge i j 3 (.inr rfl) (.inl a)
  · exact edge i j 3 (.inr rfl) (.inr a)
  · exact (edge j i 2 (.inl rfl) (.inl a)).symm
  · exact (edge j i 2 (.inl rfl) (.inr a)).symm
  · exact (edge j i 3 (.inr rfl) (.inl a)).symm
  · exact (edge j i 3 (.inr rfl) (.inr a)).symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma chordsCycle [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (three : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 3))) :
    Occurs B S (n-1) := by
  by_cases e : n % 2 = 0
  · let w := fun i : ℕ => if i=0 then 0 else if 2*i < n then n-2*i else 2*n-1-2*i
    refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
      (fun i j hi hj eq => by unfold w at eq; split_ifs at eq <;> omega) ?_ ?_
    · intro i hi; apply viaChord two three
      unfold Close w; split_ifs <;> first | contradiction | omega
    · apply viaChord two three
      unfold Close w; split_ifs <;> omega
  · let w := fun i : ℕ => if i=0 then 0 else if i = 1 then 3 else
      if 2*i+1 < n then 2*i+2 else if 2*i+1 = n then 1 else if i = n-2 then 2 else 2*n-1-2*i
    refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
      (fun i j hi hj eq => by unfold w at eq; split_ifs at eq <;> omega) ?_ ?_
    · intro i hi; apply viaChord two three
      unfold Close w; split_ifs <;> first | contradiction | omega
    · apply viaChord two three
      unfold Close w; split_ifs <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem shorten (hl : 7 ≤ n) (cycle : Occurs R S n)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y) :
    Occurs R S (n-1) ∨ Occurs B S (n-1) ∨ (n%2 = 0 ∧ Occurs R S (n-2)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨u,ui,um,us⟩ := cycle
  have t : Tour R S n u := ⟨ui,um,us⟩
  by_contra! bad
  have two := forced t pal (by decide : 2 ≤ 2) (by omega)
    (by rw [show n-2+1=n-1 by omega]; exact bad.1)
  exact bad.2.1 (chordsCycle hl t two (threeForced hl t pal two bad.1 bad.2.1 bad.2.2))

end Erdos556.Repair.TwoColour

namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {R B : SimpleGraph V} {k n : ℕ} {S : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma triangle {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : R.Adj x y) (yz : R.Adj y z) (zx : R.Adj z x) :
    Occurs R S 3 := by
  exact cycleOfList (L:=[x,y,z]) (by simp [xy.ne,yz.ne,zx.ne.symm]) (by simp [hx,hy,hz])
    rfl rfl (by simp [xy,yz]) zx
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma starTriangle (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    {x : V} (hx : x ∈ S) {D : Finset V} (sub : D ⊆ S) (size : 2 < #D)
    (star : ∀ z ∈ D, R.Adj x z) : Occurs R S 3 ∨ Occurs B S 3 := by
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp size
  rcases pal _ (sub hu) _ (sub hv) uv with a | a
  · exact Or.inl (triangle hx (sub hu) (sub hv) (star _ hu) a (star _ hv).symm)
  rcases pal _ (sub hv) _ (sub hw) vw with b | b
  · exact Or.inl (triangle hx (sub hv) (sub hw) (star _ hv) b (star _ hw).symm)
  rcases pal _ (sub hw) _ (sub hu) uw.symm with c | c
  · exact Or.inl (triangle hx (sub hw) (sub hu) (star _ hw) c (star _ hu).symm)
  exact Or.inr (triangle (sub hu) (sub hv) (sub hw) a b c)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma r33 (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y) (lo : 6 ≤ #S) :
    Occurs R S 3 ∨ Occurs B S 3 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
  let U := S.erase x
  let A := U.filter (R.Adj x)
  have au : A ⊆ U := filter_subset ..
  by_cases h : 2 < #A
  · exact starTriangle pal hx (au.trans (erase_subset ..)) h (fun _ m => (mem_filter.mp m).2)
  have q : 2 < #(U \ A) := by
    rw [card_sdiff_of_subset au]
    unfold U; rw [card_erase_of_mem hx]; omega
  refine Or.symm (starTriangle (fun x hx y hy ne => (pal x hx y hy ne).symm)
    hx (sdiff_subset.trans (erase_subset ..)) q ?_)
  intro y hy
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp a
  exact (pal _ hx _ m ne.symm).resolve_left (fun t => b (mem_filter.mpr ⟨a,t⟩))

def Either (R B : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  Occurs R S n ∨ Occurs B S n
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma descend (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (lo : 2*k+2 ≤ n) (cy : Either R B S n) :
    Either R B S (2*k+2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases en : 2*k+2 = n
    · rwa [en]
    have geom (A F : SimpleGraph V)
        (c : Occurs A S n)
        (p : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A.Adj x y ∨ F.Adj x y)
        (a : ∀ m, Occurs A S m → Either R B S m)
        (b : ∀ m, Occurs F S m → Either R B S m) : Either R B S (2*k+2) := by
      rcases shorten (by omega) c p with h|h|⟨par,h⟩
      · exact ih _ (by omega : n-1 < n) (by omega) (a _ h)
      · exact ih _ (by omega : n-1 < n) (by omega) (b _ h)
      · exact ih _ (by omega : n-2 < n) (by omega) (a _ h)
    rcases cy with h|h
    · exact geom R B h pal (fun _ => Or.inl) (fun _ => Or.inr)
    · exact geom B R h (fun x hx y hy ne => (pal x hx y hy ne).symm)
        (fun _ => Or.inr) (fun _ => Or.inl)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma occ_le (cy : Occurs R S n) : n ≤ #S := by
  obtain ⟨f,fi,fm,_⟩ := cy
  have h := Fintype.card_le_of_injective (fun i => (⟨f i,fm i⟩ : ↥S))
    (fun _ _ e => fi (congrArg Subtype.val e))
  simpa using h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma maximal (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (sz : #S = 3*k+2) (hn : 3 ≤ n) (cy : Occurs R S n)
    (top : ∀ q, Either R B S q → q ≤ n) (ban : n ≠ 2*k+1) : 2*k+2 ≤ n := by
  classical
  by_contra! small
  obtain ⟨f,fi,fm,fe⟩ := cy
  let C := univ.image f
  have sub : C ⊆ S := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact fm _
  have card : #(S \ C) + n = 3*k+2 := by
    have h := card_sdiff_add_card_eq_card sub
    simpa only [C,card_image_of_injective _ fi,card_univ,Fintype.card_fin,sz] using h
  have F : Ring R S (S \ C) n f :=
    ⟨by omega,fi,fm,fun i h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ i)),
      sdiff_subset,fe,fun _ h => top _ (.inl h)⟩
  have u := top _ (.inr (extend F pal (by omega) (by omega) hn))
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twoColours (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (sz : #S = 3*k+2) (ban : ¬ Either R B S (2*k+1)) :
    Either R B S (2*k+2) := by
  classical
  let L := Nat.findGreatest (Either R B S) #S
  have tri : Either R B S 3 := r33 pal (by omega)
  have top (q : ℕ) (h : Either R B S q) : q ≤ L := by
    by_contra! e
    exact Nat.findGreatest_is_greatest e (h.elim occ_le occ_le) h
  have low := top 3 tri
  have cy : Either R B S L := Nat.findGreatest_spec (by omega : 3 ≤ #S) tri
  have ne : L ≠ 2*k+1 := fun e => ban (e ▸ cy)
  apply descend pal hk _ cy
  rcases cy with h|h
  · exact maximal pal hk sz low h top ne
  · exact maximal (fun x hx y hy t => (pal x hx y hy t).symm)
      hk sz low h (fun q h => top q h.symm) ne

end Erdos556.Repair.TwoColour

namespace Erdos556.Repair
open TwoColour Levels
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem evenOfAvoid {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (U : List (Vertex m)) (nd : U.Nodup) (free : Free c g U) (size : U.length = 3*k+2) :
    EvenSideCycle c g k U := by
  have palette : ∀ g : Color, ∃ r b : Color, r ≠ g ∧ b ≠ g ∧
      ∀ t : Color, t ≠ g → t = r ∨ t = b := by decide
  obtain ⟨r,b,rg,bg,cols⟩ := palette g
  let R := c.colourGraph r
  let B := c.colourGraph b
  let S := U.toFinset
  have split (x : Vertex m) (hx : x ∈ S) (y : Vertex m) (hy : y ∈ S) (ne : x ≠ y) :
      R.Adj x y ∨ B.Adj x y := by
    rcases cols _ (free x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) ne) with e|e
    · exact .inl ⟨ne,e⟩
    · exact .inr ⟨ne,e⟩
  have sz : S.card = 3*k+2 := (List.toFinset_card_of_nodup nd).trans size
  have no (t : Color) : ¬ Occurs (c.colourGraph t) S (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,t,fun _ _ e => fi e,fun i => (fe i).2⟩
  have ok (t : Color) (ng : t ≠ g) (p : Occurs (c.colourGraph t) S (2*k+2)) :
      EvenSideCycle c g k U := by
    obtain ⟨f,fi,fm,fe⟩ := p
    exact ⟨t,f,ng,fi,fun i => List.mem_toFinset.mp (fm i),fun i => (fe i).2⟩
  exact (twoColours split hk sz (fun h => h.elim (no r) (no b))).elim (ok r rg) (ok b bg)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sideLawExact {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) : SideLaw c g k :=
  sideLawOfEven (by omega) avoid (evenOfAvoid hk avoid)

end Erdos556.Repair
end

theorem OMA.solution : OMA.R_oeis_a389335_R2_H4_R1.H1 := by
  intro m k hk c sym avoid g
  apply Erdos556.Repair.sideLawExact (g:=g) (c:=⟨c,sym⟩) hk
  rintro ⟨f,r,h,t⟩
  exact avoid ⟨f,r,fun {_ _} e => h _ _ e,t⟩
