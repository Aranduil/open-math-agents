import OMAReductions.R_oeis_a389335_R2_H3_R1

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

def EarlyCap : Prop :=
  ∀ k m : ℕ, 4 ≤ k → k ≤ 9 → m = 8*k+1 →
    ∀ G : SimpleGraph (Fin m), ∀ [DecidableRel G.Adj],
    let e := fun S : Finset (Fin m) => (∑ i ∈ S, (S.filter (G.Adj i)).card) / 2
    let cyc := fun (S : Finset (Fin m)) (n : ℕ) => ∃ f : Fin n → Fin m, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ¬cyc Finset.univ (2*k+1) →
    (∀ B : Finset (Fin m), (5 ≤ k ∧ k ≤ 7 → B.card ≤ 8*k-7) →
      (¬∃ n, 3 ≤ n ∧ n%2=1 ∧ cyc B n) → e B ≤ k*B.card) →
    e Finset.univ ≤ k*m + (if k=4 then 43 else if k=5 then 64 else
      if k=6 then 87 else if k=7 then 106 else if k=8 then 156 else 179)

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

-- CoreMax
section
namespace Erdos556.Core

abbrev Mask (m : Nat) := Fin m → Bool

variable {m : Nat}

def join (S T : Mask m) : Mask m := fun i => S i || T i

def Apart (S T : Mask m) : Prop := ∀ i, S i = true → T i = false

def size (S : Mask m) : Nat := (List.finRange m).countP S

def edges (c : Coloring m) (r : Color) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => (i, j)).filter
      fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)

def inside (S : Mask m) (p : Fin m × Fin m) : Bool := S p.1 && S p.2

def across (S T : Mask m) (p : Fin m × Fin m) : Bool :=
  (S p.1 && T p.2) || (T p.1 && S p.2)

def e (c : Coloring m) (r : Color) (S : Mask m) : Nat :=
  (edges c r).countP (inside S)

def cut (c : Coloring m) (r : Color) (S T : Mask m) : Nat :=
  (edges c r).countP (across S T)

def phi (c : Coloring m) (r : Color) (k : Nat) (S : Mask m) : Int :=
  (e c r S : Int) - (↑(k * size S) : Int)

def Bip (c : Coloring m) (r : Color) (S : Mask m) : Prop :=
  ∃ side : Mask m, ∀ i j, i ≠ j → S i = true → S j = true →
    c.color i j = r → side i ≠ side j

structure Optimal (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (B : Mask m) : Prop where
  ok : P B
  best : ∀ X, P X → phi c r k X ≤ phi c r k B
  least : ∀ X, P X → phi c r k X = phi c r k B → size B ≤ size X
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem size_join {S T : Mask m} (h : Apart S T) :
    size (join S T) = size S + size T := by
  unfold size
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have point : (if join S T i then 1 else 0 : Nat) =
        (if S i then 1 else 0) + (if T i then 1 else 0) := by
      have ni := h i
      unfold join
      cases hs : S i <;> cases ht : T i <;> simp_all
    simp only [List.countP_cons, point]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem split_indicator {S T : Mask m} (h : Apart S T) (p : Fin m × Fin m) :
    (if inside (join S T) p then 1 else 0 : Nat) =
      (if inside S p then 1 else 0) + (if inside T p then 1 else 0) +
      (if across S T p then 1 else 0) := by
  have ha := h p.1
  have hb := h p.2
  unfold inside join across
  cases sa : S p.1 <;> cases sb : S p.2 <;>
    cases ta : T p.1 <;> cases tb : T p.2 <;> simp_all
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem e_join (c : Coloring m) (r : Color) {S T : Mask m} (h : Apart S T) :
    e c r (join S T) = e c r S + e c r T + cut c r S T := by
  unfold e cut
  induction edges c r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, split_indicator h p]
    omega

variable {c : Coloring m} {r : Color} {k : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem gain {A X : Mask m} (h : Apart A X) :
    phi c r k (join A X) = phi c r k A + ↑(e c r X + cut c r A X) - ↑(k * size X) := by
  unfold phi
  rw [size_join h, Nat.mul_add, e_join c r h]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extension {P : Mask m → Prop} {B X : Mask m}
    (opt : Optimal c r k P B) (h : Apart B X) (ok : P (join B X)) :
    e c r X + cut c r B X ≤ k * size X := by
  have cmp := opt.best _ ok
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem strict_of_smaller {P : Mask m → Prop} {B A : Mask m}
    (opt : Optimal c r k P B) (ok : P A) (sm : size A < size B) :
    phi c r k A < phi c r k B := by
  have le := opt.best _ ok
  have ne : phi c r k A ≠ phi c r k B := fun eq => Nat.not_le_of_gt sm (opt.least _ ok eq)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_deletion {A X : Mask m} (opt : Optimal c r k (Bip c r) (join A X))
    (h : Apart A X) (pos : 0 < size X) :
    k * size X < e c r X + cut c r A X := by
  have ok : Bip c r A := by
    obtain ⟨side, good⟩ := opt.ok
    refine ⟨side, fun i j ne ai aj col => good i j ne ?_ ?_ col⟩
    · simp [join, ai]
    · simp [join, aj]
  have cmp := strict_of_smaller opt ok (by rw [size_join h]; omega)
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem minimum {α : Type} (P : α → Prop) (rank : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rank y ≤ rank z := by
  generalize heq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, P y ∧ rank y < rank x
    · obtain ⟨y, hy, lt⟩ := h
      exact ih (rank y) (by omega) y hy rfl
    · refine ⟨x, hx, fun z hz => Nat.le_of_not_gt ?_⟩
      exact fun lt => h ⟨z, hz, lt⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem optimize (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (x : Mask m) (hx : P x) :
    ∃ B, Optimal c r k P B := by
  let gap := fun S => (edges c r).length - e c r S + k * size S
  have relate (S : Mask m) : (gap S : Int) + phi c r k S = ↑(edges c r).length := by
    have bound : e c r S ≤ (edges c r).length := List.countP_le_length
    unfold gap phi
    omega
  obtain ⟨Y, hy, low⟩ := minimum P gap x hx
  obtain ⟨B, ⟨hb, eq⟩, small⟩ :=
    minimum (fun S => P S ∧ gap S = gap Y) size Y ⟨hy, rfl⟩
  have rb := relate B
  refine ⟨B, hb, ?_, ?_⟩
  · intro X ok
    have rx := relate X
    have cmp := low X ok
    omega
  · intro X ok tie
    have rx := relate X
    exact small X ⟨ok, by omega⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_core (c : Coloring m) (r : Color) (k : Nat) :
    ∃ B, Optimal c r k (Bip c r) B ∧ (0 < size B → k * size B < e c r B) := by
  let Z : Mask m := fun _ => false
  have ok : Bip c r Z := ⟨Z, fun _ _ _ h => Bool.noConfusion h⟩
  obtain ⟨B, opt⟩ := optimize c r k (Bip c r) Z ok
  refine ⟨B, opt, fun pos => ?_⟩
  have sz : size Z = 0 := List.countP_eq_zero.mpr (by simp [Z])
  have ez : e c r Z = 0 := List.countP_eq_zero.mpr (by simp [inside, Z])
  have cmp := strict_of_smaller opt ok (by omega)
  unfold phi at cmp
  rw [sz, ez, Nat.mul_zero] at cmp
  omega

end Erdos556.Core
end

-- OddCoreBridge
section
namespace Erdos556.Core

variable {m k : Nat} {c : Coloring m} {g : Color} {A B : Mask m}
variable {x : Vertex m}

def verts (A : Mask m) := (List.finRange m).filter A
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

@[simp] theorem mem_verts : x ∈ verts A ↔ A x = true := by
  simp [verts,List.mem_finRange]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

@[simp] theorem verts_length (A : Mask m) : (verts A).length = size A := by
  rw [size,List.countP_eq_length_filter,verts]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem distinctVerts (A : Mask m) : (verts A).Nodup :=
  (List.nodup_finRange _).filter _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem verts_join (ab : Apart A B) : (verts (join A B)).Perm (verts A ++ verts B) := by
  have d := List.nodup_append.mpr ⟨distinctVerts A, distinctVerts B, by
    intro i hi j hj eq
    subst j
    exact Bool.false_ne_true ((ab i (mem_verts.mp hi)).symm.trans (mem_verts.mp hj))⟩
  apply (List.perm_ext_iff_of_nodup (distinctVerts _) d).mpr
  intro i
  simp [join]

def one (x : Vertex m) : Mask m := fun i => decide (i = x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem verts_one (x : Vertex m) : verts (one x) = [x] := by
  have perm : (verts (one x)).Perm [x] := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) (by simp)).mpr
    intro i
    simp [one]
  exact List.perm_singleton.mp perm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

@[simp] theorem size_one (x : Vertex m) : size (one x) = 1 := by
  rw [← verts_length,verts_one]; rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem productTranspose (L M : List (Vertex m))
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP p = (M ×ˢ L).countP (fun q => p q.swap) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    clear ih
    induction M with
    | nil => simp
    | cons j M ih =>
      simp only [List.map_cons,List.product_cons,List.countP_cons,List.countP_append,
        Prod.swap_prod_mk] at ih ⊢
      omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem productRestrict (L M : List (Vertex m)) (A B : Mask m)
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP (fun q => (p q && A q.1) && B q.2) =
      ((L.filter A) ×ˢ (M.filter B)).countP p := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    by_cases h : A i = true
    · simp only [List.filter_cons,if_true,List.product_cons,List.countP_append,
        List.countP_map,List.countP_filter,Function.comp_def,h,Bool.and_true]
    · simp [h,List.countP_map,Function.comp_def]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem countSplit {P Q R : Vertex m × Vertex m → Bool}
    (h : ∀ q, P q = (Q q || R q)) (sep : ∀ q, Q q = true → R q = false)
    (L : List (Vertex m × Vertex m)) :
    L.countP P = L.countP Q + L.countP R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,h,ih]
    by_cases e : Q a = true
    · rw [sep a e,e]; simp; omega
    · simp [e]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutProduct (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B = ((verts A) ×ˢ (verts B)).countP
      (fun q => decide (c.color q.1 q.2 = g)) := by
  let L := List.finRange m
  let p := fun q : Vertex m × Vertex m =>
    decide (q.1 < q.2 ∧ c.color q.1 q.2 = g)
  let d := fun q : Vertex m × Vertex m => decide (c.color q.1 q.2 = g)
  let r := fun q => p q && A q.1 && B q.2
  let s := fun q => p q && B q.1 && A q.2
  change ((L ×ˢ L).filter p).countP (across A B) = _
  rw [List.countP_filter,countSplit (Q := r) (R := s) ?_ ?_]
  · rw [productTranspose L L s]
    rw [← countSplit (P := fun q => d q && A q.1 && B q.2) ?_ ?_]
    · exact productRestrict L L A B d
    · rintro ⟨i,j⟩
      simp only [Prod.swap_prod_mk,r,s,p,d,c.symmetric j i]
      by_cases h : A i = true
      · by_cases t : B j = true
        · have ne : i ≠ j := by intro e; subst j; simp [ab i h] at t
          rcases lt_or_gt_of_ne ne with l|l
          · simp [h,t,l,not_lt.mpr l.le]
          · simp [h,t,l,not_lt.mpr l.le]
        · simp [t]
      · simp [h]
    · rintro ⟨i,j⟩ h
      simp [r,p] at h
      simp [s,p,not_lt.mpr h.1.1.1.le]
  · rintro ⟨i,j⟩
    simp only [r,s,across]
    cases p (i,j) <;> simp
  · rintro ⟨i,j⟩ h
    simp [r] at h
    simp [s,ab i h.1.2]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutBound (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B ≤ size A * size B := by
  rw [cutProduct c g ab,List.countP_eq_length_filter,← verts_length,← verts_length B,
    ← List.length_product]
  exact List.length_filter_le _ _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutOne (c : Coloring m) (g : Color) (out : A x = false) :
    cut c g A (one x) = Repair.contacts c x g (verts A) := by
  have ab : Apart A (one x) := by
    intro i hi
    have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
    simp [one,ne]
  rw [cutProduct c g ab, verts_one,productTranspose]
  simp [List.product_cons,List.countP_map,Function.comp_def,Repair.contacts,
    fun z => c.symmetric z x]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem freeEdges (f : Repair.Free c g (verts A)) : e c g A = 0 := by
  apply List.countP_eq_zero.mpr
  rintro ⟨i,j⟩ h t
  simp only [edges,List.mem_filter,decide_eq_true_eq] at h
  simp only [inside,Bool.and_eq_true] at t
  exact f _ (mem_verts.mpr t.1) _ (mem_verts.mpr t.2) h.2.1.ne h.2.2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem shores (bip : Bip c g B) :
    ∃ L R : Mask m, Apart L R ∧ join L R = B ∧
      Repair.Free c g (verts L) ∧ Repair.Free c g (verts R) ∧
      e c g B = cut c g L R ∧ size B = size L + size R ∧
      e c g B ≤ size L * size R := by
  obtain ⟨s,h⟩ := bip
  let side := fun t : Bool => fun i => B i && decide (s i = t)
  have ab : Apart (side false) (side true) := by
    intro i hi
    simp [side] at hi
    simp [side,hi]
  have eq : join (side false) (side true) = B := by
    funext i
    cases hs : s i <;> simp [join,side,hs]
  have free (t : Bool) : Repair.Free c g (verts (side t)) := by
    intro i hi j hj ne e
    simp [side] at hi hj
    exact h i j ne hi.1 hj.1 e (hi.2.trans hj.2.symm)
  have edge := e_join c g ab
  rw [eq,freeEdges (free false),freeEdges (free true),Nat.zero_add] at edge
  exact ⟨_,_,ab,eq,free false,free true,edge,eq ▸ size_join ab,
    edge.symm ▸ cutBound c g ab⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem addOne (out : B x = false) : Apart B (one x) := by
  intro i hi
  have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
  simp [one,ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem outsiderPrice {P : Mask m → Prop} (opt : Optimal c g k P B)
    (out : B x = false) (ok : P (join B (one x))) :
    Repair.contacts c x g (verts B) ≤ k := by
  have cap := extension opt (addOne out) ok
  rw [size_one,Nat.mul_one,cutOne c g out] at cap
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_of_parts
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B)) :
    Bip c g (join A B) := by
  refine ⟨A,?_⟩
  intro i j ne hi hj e eq
  simp only [join,Bool.or_eq_true] at hi hj
  by_cases h : A i = true
  · exact fa _ (mem_verts.mpr h) _ (mem_verts.mpr (eq.symm.trans h)) ne e
  · have nj : ¬ A j = true := fun d => h (eq.trans d)
    exact fb _ (mem_verts.mpr (hi.resolve_left h)) _ (mem_verts.mpr (hj.resolve_left nj)) ne e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem missFree (fa : Repair.Free c g (verts A))
    (miss : ∀ i ∈ verts A, c.color x i ≠ g) :
    Repair.Free c g (verts (join A (one x))) := by
  intro i hi j hj ne
  simp [join,one] at hi hj
  rcases hi with ha|rfl <;> rcases hj with hb|rfl
  · exact fa _ (mem_verts.mpr ha) _ (mem_verts.mpr hb) ne
  · rw [c.symmetric]; exact miss _ (mem_verts.mpr ha)
  · exact miss _ (mem_verts.mpr hb)
  · contradiction
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem missedShorePrice (opt : Optimal c g k (Bip c g) (join A B))
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B))
    (out : join A B x = false) (miss : ∀ i ∈ verts B, c.color x i ≠ g) :
    Repair.contacts c x g (verts (join A B)) ≤ k := by
  apply outsiderPrice opt out
  have e : join (join A B) (one x) = join A (join B (one x)) := by
    funext i
    simp [join,Bool.or_assoc]
  rw [e]
  exact bip_of_parts fa (missFree fb miss)

def dropOne (B : Mask m) (x : Vertex m) : Mask m :=
  fun i => B i && decide (i ≠ x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem insidePrice (opt : Optimal c g k (Bip c g) B) (mem : B x = true) :
    k < Repair.contacts c x g (verts (dropOne B x)) := by
  have out : dropOne B x x = false := by simp [dropOne]
  have eq : join (dropOne B x) (one x) = B := by
    funext i
    by_cases h : i = x
    · simp [join,dropOne,one,h,mem]
    · simp [join,dropOne,one,h]
  have hopt : Optimal c g k (Bip c g) (join (dropOne B x) (one x)) := eq.symm ▸ opt
  have strict := bip_deletion hopt (addOne out) (by simp)
  have no : Repair.Free c g (verts (one x)) := by
    rw [verts_one]
    intro i hi j hj ne
    exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
  rw [size_one,Nat.mul_one,freeEdges no,Nat.zero_add,cutOne c g out] at strict
  exact strict

end Erdos556.Core
end

-- Density
section
namespace Erdos556.Core

def whole (m : Nat) : Mask m := fun _ => true

variable {m : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem count_whole (c : Coloring m) (r : Color) :
    e c r (whole m) = (edges c r).length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem partition (c : Coloring m) (L : List (Fin m × Fin m)) :
    let count := fun r : Color =>
      L.countP fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)
    count 0 + count 1 + count 2 = L.countP (fun p => decide (p.1 < p.2)) := by
  dsimp only
  induction L with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    have point :
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 0 then 1 else 0 : Nat) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 1 then 1 else 0) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 2 then 1 else 0) =
        (if p.1 < p.2 then 1 else 0) := by
      have colors : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
      rcases colors (c.color p.1 p.2) with hr | hr | hr <;> simp [hr]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem colour_total (c : Coloring 33) :
    e c 0 (whole 33) + e c 1 (whole 33) + e c 2 (whole 33) = 528 := by
  simp only [count_whole, edges, ← List.countP_eq_length_filter]
  rw [partition]
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nine (c : Coloring 33) :
    ∃ r B, 176 ≤ e c r (whole 33) ∧ 44 ≤ phi c r 4 (whole 33) ∧
      Optimal c r 4 (Bip c r) B ∧ (0 < size B → 4 * size B < e c r B) := by
  have dense : ∃ r, 176 ≤ e c r (whole 33) := by
    have total := colour_total c
    by_cases h0 : 176 ≤ e c 0 (whole 33)
    · exact ⟨0, h0⟩
    by_cases h1 : 176 ≤ e c 1 (whole 33)
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨r, hr⟩ := dense
  obtain ⟨B, opt, pos⟩ := bip_core c r 4
  refine ⟨r, B, hr, ?_, opt, pos⟩
  have sz : size (whole 33) = 33 :=
    (List.countP_eq_length.mpr (fun _ _ => rfl)).trans List.length_finRange
  unfold phi
  rw [sz]
  omega

end Erdos556.Core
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

-- Nine
section
namespace Erdos556.Nine
private theorem smallSide (a d : Nat) (pos : 4*(a+d) < a*d)
    : 17 ≤ a+d ∧ 5 ≤ a ∧ 5 ≤ d := by
  by_contra! h
  have low : a+d ≤ 16 ∨ a ≤ 4 ∨ d ≤ 4 := by omega
  rcases low with e|e|e
  · have sq : 4*(a*d) ≤ (a+d)*(a+d) := by
      rcases Nat.le_total a d with t|t
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
        omega
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w d]
        omega
    have bd := Nat.mul_le_mul_left (a+d) e
    omega
  · have bd := Nat.mul_le_mul_right d e
    omega
  · have bd := Nat.mul_le_mul_left a e
    omega
open Core Repair
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y a d : Vertex 33}
def outside (B : Mask 33) : Mask 33 := fun i => !B i
theorem outside_count (B : Mask 33) : size B + size (outside B) = 33 := by
  have ap : Apart B (outside B) := by intro i h; simp [outside,h]
  have e : join B (outside B) = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  rw [← size_join ap,e]
  unfold whole size
  rw [List.countP_true,List.length_finRange]
structure Setup (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  dense : 176 ≤ e c g (whole 33)
  target : 44 ≤ phi c g 4 (whole 33)
  opt : Optimal c g 4 (Bip c g) B
  ap : Apart L R
  union : join L R = B
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  el : e c g B = cut c g L R
  split : size B = size L + size R
  bound : e c g B ≤ size L * size R
  strict : 0 < size B → 4 * size B < e c g B
  degree : ∀ i ∈ verts B, 5 ≤ contacts c i g (verts (dropOne B i))
  range : size B = 0 ∨ (17 ≤ size B ∧ 5 ≤ size L ∧ 5 ≤ size R)
theorem setup (c : Coloring 33) : ∃ g B L R, Setup c g B L R := by
  obtain ⟨g,B,de,t,opt,pos⟩ := Core.nine c
  obtain ⟨L,R,ap,u,fl,fr,el,s,bd⟩ := shores opt.ok
  refine ⟨g,B,L,R,de,t,opt,ap,u,fl,fr,el,s,bd,pos,
    fun _ hi => insidePrice opt (mem_verts.mp hi),?_⟩
  by_cases empty : size B = 0
  · exact .inl empty
  · have pr := pos (by omega)
    rw [s] at pr ⊢
    exact .inr (smallSide _ _ (lt_of_lt_of_le pr bd))
end Erdos556.Nine
end

-- OddBlock
section
namespace Erdos556.OddBlock
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S H A B X : Finset V} {k : Nat} {z w : V}
def OddIn (S : Finset V) := ∃ l : Nat, 3 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l
def Piece (H S : Finset V) (z : V) :=
  S ⊆ H ∧ z ∈ S ∧ ∀ x ∈ S, x ≠ z → ∀ y ∈ H, G.Adj x y → y ∈ S
def NoCut (S : Finset V) :=
  ∀ z ∈ S, ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S.erase z → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b
end Erdos556.OddBlock
end

-- OddLong
section
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}
section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}
def cutGraph (f : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x % 2 ≠ f y % 2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩
omit [DecidableEq V] in
theorem chainMod (a : L.head? = some x) (b : L.getLast? = some y)
    (p : L.IsChain (cutGraph G f).Adj) : (f x + L.length)%2 = (f y + 1)%2 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp a
  induction l generalizing x with
  | nil =>
    have h : x=y := Option.some.inj b
    rw [h];rfl
  | cons z l ih =>
    obtain ⟨⟨_,ne⟩,rest⟩ := List.isChain_cons_cons.mp p
    have h := ih (x:=z) rfl (by rwa [List.getLast?_cons_cons] at b) rest
    rw [List.length_cons];omega
end Colouring
end Erdos556.OddLong
end

-- OddBip
section
namespace Erdos556.OddBip
open Finset SimpleGraph Levels OddBlock OddLong
variable {V : Type} (G : SimpleGraph V) {S : Finset V} {x y z : V} {f : V → Nat}
def Flip (S : Finset V) (x : V) (f : V → Nat) (z : V) :=
  ∃ (L : List V) (w : V), L.head? = some z ∧ L.getLast? = some w ∧
    L.Nodup ∧ L.IsChain G.Adj ∧ (∀ u ∈ L, u ∈ S) ∧ G.Adj x w ∧ f w%2 = 1
theorem spread (hz : Flip G S x f z) (ys : y ∈ S) (zy : G.Adj z y) : Flip G S x f y := by
  obtain ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩ := hz
  by_cases ym : y ∈ L
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp ym
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at tl
    exact ⟨y :: b,w,rfl,tl,nd.of_append_right,ch.right_of_append,
      fun u hu => mem _ (List.mem_append_right a hu),xw,fw⟩
  refine ⟨y::L,w,rfl,?_,List.nodup_cons.mpr ⟨ym,nd⟩,?_,?_,xw,fw⟩
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    rwa [List.getLast?_cons_cons]
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    exact List.IsChain.cons_cons zy.symm ch
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact ys
    · exact mem _ h
theorem close {P : List V} (nd : P.Nodup) (chain : P.IsChain G.Adj)
    (mem : ∀ u ∈ P, u ∈ S) (head : P.head? = some x) (last : P.getLast? = some y)
    (xy : G.Adj x y) : Occurs G S P.length := by
  have nz : P ≠ [] := by intro e;simp [e] at head
  let w := fun i : Nat => P[i]?.getD x
  have atP (i : Nat) (hi : i < P.length) : w i = P[i] := by
    simp [w,List.getElem?_eq_getElem hi]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi;rw [atP _ hi];exact mem _ (List.getElem_mem _)
  · intro i j hi hj e;rw [atP _ hi,atP _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [atP _ (by omega),atP _ hi];exact chain.getElem i hi
  · have pos : 0 < P.length := List.length_pos_of_ne_nil nz
    rw [List.head?_eq_some_head nz,List.head_eq_getElem] at head
    rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
    rw [atP _ (by omega),atP _ pos,Option.some.inj head,Option.some.inj last]
    exact xy.symm
theorem agree [DecidableEq V] (h : ¬OddIn G (insert x S)) (nx : x ∉ S)
    (proper : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2)
    (ys : y ∈ S) (xy : G.Adj x y) : Flip G S x f y ↔ f y%2=1 := by
  constructor
  · rintro ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩
    have p : L.IsChain (cutGraph G f).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have e := ch.getElem i hi
      exact ⟨e,proper _ (mem _ (List.getElem_mem _)) _ (mem _ (List.getElem_mem _)) e⟩
    have alt := chainMod G hd tl p
    by_contra bad
    have nz : L ≠ [] := by intro e;simp [e] at hd
    have pos := List.length_pos_of_ne_nil nz
    have nd' := List.nodup_cons.mpr (show x ∉ L ∧ L.Nodup from ⟨fun hx => nx (mem _ hx),nd⟩)
    have ch' : (x :: L).IsChain G.Adj := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      exact List.IsChain.cons_cons xy ch
    have tl' : (x :: L).getLast? = some w := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      rwa [List.getLast?_cons_cons]
    have mem' : ∀ u ∈ x :: L, u ∈ insert x S := by
      intro u hu
      exact mem_insert.mpr ((List.mem_cons.mp hu).imp_right (mem _))
    have cyc := close G nd' ch' mem' rfl tl' xw
    rw [List.length_cons] at cyc
    exact h ⟨_,by omega,by omega,cyc⟩
  · intro fy
    exact ⟨[y],y,rfl,rfl,by simp,by simp,by simp [ys],xy,fy⟩
theorem colour (h : ¬OddIn G S) :
    ∃ f : V → Nat, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x S nx ih =>
    have sub : ¬OddIn G S := by
      rintro ⟨l,hl,par,v,vi,vs,va⟩
      exact h ⟨l,hl,par,v,vi,fun i => mem_insert_of_mem (vs i),va⟩
    obtain ⟨f,p⟩ := ih sub
    let g := fun y => if y=x then 1 else if Flip G S x f y then f y+1 else f y
    have old (y) (hy : y ∈ S) :
        g y = if Flip G S x f y then f y+1 else f y := by
      simp [g,show y ≠ x from fun e => nx (e ▸ hy)]
    have new (y) (hy : y ∈ S) (xy : G.Adj x y) : g x%2 ≠ g y%2 := by
      rw [show g x=1 by simp [g],old _ hy,agree G h nx p hy xy]
      split <;> omega
    refine ⟨g,?_⟩
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|us
    · exact new v ((mem_insert.mp hv).resolve_left e.ne.symm) e
    rcases mem_insert.mp hv with rfl|vs
    · exact (new u us e.symm).symm
    have iff : Flip G S x f u ↔ Flip G S x f v :=
      ⟨fun m => spread G m vs e,fun m => spread G m us e.symm⟩
    have ne := p u us v vs e
    rw [old u us,old v vs,iff]
    split <;> omega
theorem bipOfNoOdd (h : ¬OddIn G S) :
    ∃ side : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → side x ≠ side y := by
  obtain ⟨f,hf⟩ := colour G h
  refine ⟨fun z => decide (f z%2=1),?_⟩
  intro x hx y hy xy e
  have ne := hf x hx y hy xy
  simp only [decide_eq_decide] at e
  omega
end Erdos556.OddBip
end

-- Alignment
section
namespace Erdos556.Nine.Detour
open Core
abbrev Group := Finset (Vertex 33)
def restrict (S : Group) : Mask 33 := fun i => decide (i ∈ S)
theorem vertsRestrict (S : Group) : (verts (restrict S)).toFinset = S := by
  ext i; simp [restrict]
theorem sizeRestrict (S : Group) : size (restrict S) = S.card := by
  rw [←verts_length,←List.toFinset_card_of_nodup (distinctVerts _),vertsRestrict]
end Erdos556.Nine.Detour
namespace Erdos556.Nine.Blocks
open Core Repair Detour
variable {c : Coloring 33} {g : Color} {S T : Group} {x : Vertex 33}
theorem joined (S T : Group) : join (restrict S) (restrict T) = restrict (S ∪ T) := by
  funext i
  by_cases a : i ∈ S <;> simp [join,restrict,a]
theorem apart (sep : Disjoint S T) : Apart (restrict S) (restrict T) := fun _ h =>
  decide_eq_false (Finset.disjoint_left.mp sep (of_decide_eq_true h))
theorem oneMask (x : Vertex 33) : restrict {x} = one x := by
  funext i
  simp [restrict,one]
theorem insertEdges (c : Coloring 33) (g : Color) (out : x ∉ S) :
    e c g (restrict (insert x S)) = e c g (restrict S) + Six.d (c.colourGraph g) S x := by
  have zero : e c g (one x) = 0 := by
    apply freeEdges
    rw [verts_one]
    intro i m j n ne
    exact False.elim (ne ((List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm))
  have eq : S ∪ {x} = insert x S := by ext z; simp
  have un := joined S {x}
  rw [oneMask,eq] at un
  have nx : restrict S x = false := decide_eq_false out
  rw [←un,e_join _ _ (addOne nx),zero,Nat.add_zero,cutOne _ _ nx]
  congr 1
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter,vertsRestrict]
  unfold Six.d Six.N
  congr 1
  ext j
  simp only [Finset.mem_filter,decide_eq_true_eq]
  exact ⟨fun m => ⟨m.1,fun t => out (t.symm ▸ m.1),m.2⟩,fun m => ⟨m.1,m.2.2⟩⟩
end Erdos556.Nine.Blocks
namespace Erdos556.Nine
open Finset SimpleGraph Levels
private theorem alignment (c : Coloring 33) (g : Color) (S : Finset (Vertex 33)) :
    Core.e c g (Detour.restrict S) = edges (c.colourGraph g) S := by
  induction S using Finset.induction_on with
  | empty =>
    have e : Core.e c g (Detour.restrict ∅)=0 := by
      apply Core.freeEdges
      intro i hi
      have m := Core.mem_verts.mp hi
      simp [Detour.restrict] at m
    simp [e,edges]
  | @insert x S hx ih =>
    let G := c.colourGraph g
    have t := split_edges G (show {x} ⊆ insert x S by simp)
    have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
    have rem : insert x S \ {x}=S := by ext i;simp;grind
    rw [rem,one,sum_singleton,Nat.add_zero] at t
    rw [Blocks.insertEdges _ _ hx,ih]
    exact t.symm
private theorem emptyCap {c : Coloring 33} {g : Color} {B L R : Core.Mask 33}
    (s : Setup c g B L R) (empty : Core.size B=0)
    (T : Finset (Vertex 33)) (no : ¬OddBlock.OddIn (c.colourGraph g) T) :
    edges (c.colourGraph g) T ≤ 4*#T := by
  obtain ⟨side,proper⟩ := OddBip.bipOfNoOdd _ no
  have good : Core.Bip c g (Detour.restrict T) := by
    refine ⟨side,?_⟩
    intro i j ne mi mj e
    exact proper i (of_decide_eq_true mi) j (of_decide_eq_true mj) ⟨ne,e⟩
  have h := s.opt.best _ good
  have b := s.bound
  have a := s.split
  rw [show Core.size L=0 by omega,Nat.zero_mul] at b
  unfold Core.phi at h
  rw [empty,Detour.sizeRestrict,alignment] at h
  omega
theorem choose9 (bound : EarlyCap) (c : Coloring 33) (avoid : ¬HasMonoCycle c 9) :
    ∃ g B L R, Setup c g B L R ∧ Core.size B ≠ 0 := by
  obtain ⟨g,B,L,R,s⟩ := setup c
  refine ⟨g,B,L,R,s,?_⟩
  intro empty
  have miss : ¬Occurs (c.colourGraph g) univ 9 := by
    rintro ⟨v,inj,_,adj⟩
    exact avoid ⟨v,g,fun _ _ e => inj e,fun i => (adj i).2⟩
  have limit : edges (c.colourGraph g) univ ≤ 175 :=
    bound 4 33 (by decide) (by decide) rfl (c.colourGraph g) miss
      (fun T _ => emptyCap s empty T)
  rw [←alignment,show Detour.restrict univ=Core.whole 33 by
    funext i;simp [Detour.restrict,Core.whole]] at limit
  exact Nat.not_le_of_lt (show 175 < _ from s.dense) limit
end Erdos556.Nine
end

theorem OMA.solution : OMA.R_oeis_a389335_R2_H3_R1.H3 := by
  intro bound c sy avoid
  obtain ⟨g,B,L,R,s,h⟩ := Erdos556.Nine.choose9 bound ⟨c,sy⟩ avoid
  exact ⟨g,B,⟨s.dense,s.target,s.opt.ok,s.opt.best,s.opt.least,s.strict⟩,h⟩
