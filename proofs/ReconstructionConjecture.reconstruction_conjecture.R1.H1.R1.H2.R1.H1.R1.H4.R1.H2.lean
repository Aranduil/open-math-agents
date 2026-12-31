import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H4_R1

-- Credit: @yi908478-oss
/-
The local H2 obstruction on 4..7 vertices. The argument does not
use the connectedness, absence of universal vertices or clique statistics.

For a vertex v, pair a lost neighbor with a gained one in the
corresponding degree class at v. Away from v the edges are fixed, so
their original degrees must differ by one. The hypotheses rule out
exchanging twins of the vertex-deleted graph. For a suitable v the
remaining pairs share their first or their second coordinate. As many
edges are added as removed, so only a single exchange remains.
For each such exchange a vertex of the new graph has a profile
(degree and sum of neighbor degrees) absent from the original.

The finite check enumerates all endpoint maps by recursively removing
the first vertex. Both the enumeration and the rejection test are
proved sound below. Each block is checked by Lean's kernel.
-/

namespace Reattach
variable {n : Nat}
abbrev MatrixB (n : Nat) := Fin n → Fin n → Bool

def matrix (R : Fin n → Fin n) : MatrixB n :=
  fun i j => (decide (i < j) && decide (j ≤ R i)) || (decide (j < i) && decide (i ≤ R j))

def choices : (n : Nat) → ((Fin n → Fin n) → Bool) → Bool
  | 0, f => f Fin.elim0
  | k+1, f => (List.finRange (k+1)).all fun x =>
      choices k fun g => f (Fin.cases (motive := fun _ => Fin (k+1)) x (fun i => (g i).succ))

def tr (R : Fin n → Fin n) : Bool :=
  (List.finRange n).any fun i => (List.finRange n).any fun j =>
    decide (i < j) && (List.finRange n).any fun k =>
      decide (j < k) && decide (k ≤ R i) && decide (k ≤ R j)

def deg (E : MatrixB n) (i : Fin n) : Nat :=
  ((List.finRange n).filter (E i)).length

def profile (E : MatrixB n) (x : Fin n) : Nat × Nat :=
  (deg E x, ((List.finRange n).map fun y => if E x y then deg E y else 0).sum)

def move (E : MatrixB n) (v a b : Fin n) : MatrixB n :=
  let f := fun i => if i == a then false else if i == b then true else E v i
  fun i j => if i == v then f j else if j == v then f i else E i j

def differs (E : MatrixB n) (v a b : Fin n) : Bool :=
  (List.finRange n).any fun z =>
    z != v && z != a && z != b && E a z != E b z

def ps (E : MatrixB n) (v : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).filter (E v)).flatMap fun a =>
    (((List.finRange n).filter fun b =>
      v != b && !(E v b) && deg E a == deg E b + 1 && differs E v a b)).map fun b => (a,b)

def reject (E : MatrixB n) (v a b : Fin n) : Bool :=
  (List.finRange n).any fun x =>
    (List.finRange n).all fun y => profile (move E v a b) x != profile E y

def test (E : MatrixB n) (v : Fin n) : Bool :=
  let P := ps E v
  ((P.all fun p => P.all fun q => p.1 == q.1) ||
   (P.all fun p => P.all fun q => p.2 == q.2)) &&
  P.all fun p => reject E v p.1 p.2

def ok (R : Fin n → Fin n) : Bool :=
  (List.finRange n).any (test (matrix R)) || !(tr R)

def slot {m : Nat} (f : (Fin (m+1) → Fin (m+1)) → Bool) (a : Fin (m+1))
    (g : Fin m → Fin m) : Bool :=
  f (Fin.cases (motive := fun _ => Fin (m+1)) a (fun i => (g i).succ))

def six (a : Fin 6) := choices 5 (slot ok a)
def seven (a : Fin 7) (b : Fin 6) := choices 5 (slot (slot ok a) b)

private theorem choices_sound (k : Nat) (f : (Fin k → Fin k) → Bool)
    (h : choices k f = true) (R : Fin k → Fin k) (hr : ∀ i, i ≤ R i) : f R = true := by
  induction k with
  | zero =>
    have e : R = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [e]
    exact h
  | succ k ih =>
    rw [choices, List.all_eq_true] at h
    have hpos : ∀ i : Fin k, R i.succ ≠ 0 := by
      intro i he
      have hi := hr i.succ
      rw [he] at hi
      simp at hi
    let g := fun i : Fin k => (R i.succ).pred (hpos i)
    have hg : ∀ i, i ≤ g i := by
      intro i
      have hi := hr i.succ
      simp only [g, Fin.le_def, Fin.val_pred, Fin.val_succ] at *
      omega
    have hh := ih _ (h (R 0) (List.mem_finRange _)) g hg
    have H : (Fin.cases (motive := fun _ => Fin (k+1)) (R 0) (fun i => (g i).succ)) = R := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Fin.cases_succ]
        exact Fin.succ_pred _ _
    rw [H] at hh
    exact hh

private theorem in_ps (E : MatrixB n) (v a b : Fin n) (ha : E v a = true)
    (hv : v ≠ b) (hb : E v b = false) (hd : deg E a = deg E b + 1)
    (hz : differs E v a b = true) : (a,b) ∈ ps E v := by
  refine List.mem_flatMap.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_finRange _, ha⟩, ?_⟩
  exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hv,hb,hd,hz]⟩, rfl⟩

private theorem differs_of (E : MatrixB n) (v a b : Fin n)
    (h : ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → E a z = E b z) :
    differs E v a b = true := by
  apply Classical.byContradiction
  intro hc
  apply h
  intro z hv ha hb
  apply Classical.byContradiction
  intro ne
  exact hc (List.any_eq_true.mpr ⟨z,List.mem_finRange _, by simp [hv, ha, hb, ne]⟩)

private theorem test_props (E : MatrixB n) (v : Fin n)
    (h : test E v = true) :
    ((∀ p ∈ ps E v, ∀ q ∈ ps E v, p.1 = q.1) ∨
      (∀ p ∈ ps E v, ∀ q ∈ ps E v, p.2 = q.2)) ∧
    ∀ p ∈ ps E v, ∃ x, ∀ y, profile (move E v p.1 p.2) x ≠ profile E y := by
  simpa [test, reject, List.all_eq_true, List.any_eq_true] using h

open SimpleGraph Finset
open scoped Classical

noncomputable def hist (G : SimpleGraph (Fin n)) (x : Fin n) (d : Nat) : Nat :=
  ∑ y, if G.Adj y x ∧ G.degree y = d then 1 else 0

noncomputable def nbrs (G : SimpleGraph (Fin n)) (x : Fin n) (d : Nat) :=
  Finset.univ.filter fun y => G.Adj y x ∧ G.degree y = d

private theorem hist_card (G : SimpleGraph (Fin n)) (x : Fin n) (d : Nat) :
    hist G x d = (nbrs G x d).card := by
  simp only [hist, nbrs, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

private theorem deg_true {E : MatrixB n} {G : SimpleGraph (Fin n)}
    (H : ∀ i j, E i j = true ↔ G.Adj i j) (i : Fin n) : deg E i = G.degree i := by
  rw [deg, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      ← G.card_neighborFinset_eq_degree]
  congr 1
  ext a
  simp [H, SimpleGraph.mem_neighborFinset]

private theorem profile_val {E : MatrixB n} {G : SimpleGraph (Fin n)}
    (H : ∀ i j, E i j = true ↔ G.Adj i j) (i : Fin n) :
    profile E i = (G.degree i, ∑ d ∈ Finset.range n, d * hist G i d) := by
  unfold profile
  rw [deg_true H, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  congr 1
  simp only [H, deg_true H, hist, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hx : G.degree x < n := by simpa using G.degree_lt_card_verts x
  by_cases ha : G.Adj i x
  · simp [ha, ha.symm, Finset.sum_ite_eq, hx]
  · have hn : ¬ G.Adj x i := fun h => ha h.symm
    simp [ha, hn]

private theorem deg_change (G K : SimpleGraph (Fin n)) (v : Fin n)
    (H : ∀ x y, x ≠ v → y ≠ v → (G.Adj x y ↔ K.Adj x y))
    (x : Fin n) (h : G.Adj v x) :
    G.degree x = K.degree x + if K.Adj v x then 0 else 1 := by
  have hsame : (G.neighborFinset x).erase v = (K.neighborFinset x).erase v := by
    ext y
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun hy => H x y h.ne.symm hy
  have h₁ : v ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 h.symm
  rw [← G.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree,
      ← Finset.card_erase_add_one h₁, hsame]
  by_cases hb : K.Adj v x
  · rw [if_pos hb, Nat.add_zero, Finset.card_erase_add_one ((K.mem_neighborFinset _ _).2 hb.symm)]
    rfl
  · rw [if_neg hb, Finset.erase_eq_of_notMem]
    simp [K.adj_comm x v, hb]

private theorem pair_move (G K : SimpleGraph (Fin n)) (v : Fin n)
    (H : ∀ x y, x ≠ v → y ≠ v → (G.Adj x y ↔ K.Adj x y))
    (he : ∀ d, hist G v d = hist K v d)
    (a : Fin n) (ha : G.Adj v a) (hna : ¬ K.Adj v a) :
    ∃ b, K.Adj v b ∧ ¬ G.Adj v b ∧ G.degree a = K.degree b := by
  let d := G.degree a
  have hd : (nbrs G v d).card = (nbrs K v d).card := by
    simpa only [hist_card] using he d
  have h : ¬ nbrs K v d ⊆ nbrs G v d := by
    intro h
    have eq := Finset.eq_of_subset_of_card_le h hd.le
    have hmem : a ∈ nbrs K v d := eq.symm ▸ (show a ∈ nbrs G v d by simp [nbrs,ha.symm,d])
    exact hna (Finset.mem_filter.mp hmem).2.1.symm
  obtain ⟨b,hb,hnb⟩ := Finset.not_subset.mp h
  obtain ⟨hbk,hdeg⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨b,hbk.symm,?_,hdeg.symm⟩
  intro hbg
  have dd := deg_change G K v H b hbg
  rw [if_pos hbk.symm, Nat.add_zero] at dd
  exact hnb (Finset.mem_filter.mpr ⟨mem_univ _, hbg.symm, dd.trans hdeg⟩)

private theorem collapse (G K : SimpleGraph (Fin n)) (v : Fin n)
    (H : ∀ x y, x ≠ v → y ≠ v → (G.Adj x y ↔ K.Adj x y))
    (diff : ∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
       ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z))
    (hne : ¬ Nonempty (G ≃g K))
    (hv : G.degree v = K.degree v) (he : ∀ d, hist G v d = hist K v d)
    (E : MatrixB n) (H0 : ∀ i j, E i j = true ↔ G.Adj i j)
    (ht : test E v = true) :
    ∃ a b, (a,b) ∈ ps E v ∧ ∀ i j, move E v a b i j = true ↔ K.Adj i j := by
  let A := G.neighborFinset v \ K.neighborFinset v
  let B := K.neighborFinset v \ G.neighborFinset v
  have eq : A.card = B.card := Finset.card_sdiff_comm hv
  have left (x) : x ∈ A ↔ G.Adj v x ∧ ¬ K.Adj v x := by simp [A]
  have right (x) : x ∈ B ↔ K.Adj v x ∧ ¬ G.Adj v x := by simp [B]
  have card : G.neighborFinset v ≠ K.neighborFinset v := by
    intro e
    have h : ∀ x, G.Adj v x ↔ K.Adj v x := by
      intro x
      rw [← G.mem_neighborFinset, ← K.mem_neighborFinset, e]
    have hgraph : G = K := by
      apply SimpleGraph.ext
      funext i j
      apply propext
      by_cases hi : i = v
      · exact hi ▸ h j
      by_cases hj : j = v
      · rw [hj, G.adj_comm, K.adj_comm]
        exact h i
      exact H i j hi hj
    exact hne (by rw [hgraph]; exact ⟨SimpleGraph.Iso.refl⟩)
  have ne : A.Nonempty := by
    by_contra emp
    apply card
    apply Finset.eq_of_subset_of_card_le _ hv.ge
    intro x hx
    by_contra hn
    exact emp ⟨x, Finset.mem_sdiff.mpr ⟨hx, hn⟩⟩
  have Hp (a b) (ha : a ∈ A) (hb : b ∈ B) (hd : G.degree a = K.degree b) :
      (a,b) ∈ ps E v := by
    obtain ⟨ha1,ha2⟩ := (left _).mp ha
    obtain ⟨hb1,hb2⟩ := (right _).mp hb
    have dd := deg_change K G v (fun x y hx hy => (H x y hx hy).symm) b hb1
    rw [if_neg hb2] at dd
    refine in_ps E v a b ((H0 v a).mpr ha1) hb1.ne ?_ ?_ ?_
    · cases e : E v b with
      | false => rfl
      | true => exact (hb2 ((H0 v b).mp e)).elim
    · rw [deg_true H0, deg_true H0, hd, dd]
    · apply differs_of
      intro h
      apply diff a b ha1 ha2 hb2 hb1
      intro z hz az bz
      rw [← H0, ← H0, h z hz az bz]
  have L : ∀ a ∈ A, ∃ b ∈ B, (a,b) ∈ ps E v := by
    intro a ha
    obtain ⟨ha1,ha2⟩ := (left _).mp ha
    obtain ⟨b,hb1,hb2,hd⟩ := pair_move G K v H he a ha1 ha2
    have hb := (right b).mpr ⟨hb1,hb2⟩
    exact ⟨b,hb,Hp a b ha hb hd⟩
  have R : ∀ b ∈ B, ∃ a ∈ A, (a,b) ∈ ps E v := by
    intro b hb
    obtain ⟨hb1,hb2⟩ := (right _).mp hb
    obtain ⟨a,ha1,ha2,hd⟩ := pair_move K G v (fun x y hx hy => (H x y hx hy).symm)
      (fun d => (he d).symm) b hb1 hb2
    have ha := (left a).mpr ⟨ha1,ha2⟩
    exact ⟨a,ha,Hp a b ha hb hd.symm⟩
  have hcard : A.card ≤ 1 := by
    rcases (test_props E v ht).1 with h | h
    · refine Finset.card_le_one.mpr ?_
      intro a ha c hc
      obtain ⟨b,_,hp⟩ := L a ha
      obtain ⟨d,_,hq⟩ := L c hc
      exact h (a,b) hp (c,d) hq
    · rw [eq]
      refine Finset.card_le_one.mpr ?_
      intro b hb d hd
      obtain ⟨a,_,hp⟩ := R b hb
      obtain ⟨c,_,hq⟩ := R d hd
      exact h (a,b) hp (c,d) hq
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,hp⟩ := L a ha
  obtain ⟨ha1,ha2⟩ := (left _).mp ha
  obtain ⟨hb1,hb2⟩ := (right _).mp hb
  have hneab : b ≠ a := fun e => hb2 (e.symm ▸ ha1)
  have hm (x : Fin n) :
      (if x == a then false else if x == b then true else E v x) = true ↔ K.Adj v x := by
    by_cases xa : x = a
    · simp [xa,ha2]
    by_cases xb : x = b
    · simp [xb,hneab,hb1]
    simp only [beq_iff_eq, if_neg xa, if_neg xb, H0]
    constructor
    · intro hx
      by_contra hc
      exact xa (Finset.card_le_one.mp hcard x ((left x).mpr ⟨hx,hc⟩) a ha)
    · intro hx
      by_contra hc
      exact xb (Finset.card_le_one.mp (eq ▸ hcard : B.card ≤ 1) x
        ((right x).mpr ⟨hx,hc⟩) b hb)
  refine ⟨a,b,hp,?_⟩
  intro i j
  by_cases hi : i = v
  · subst i
    simpa [move] using hm j
  by_cases hj : j = v
  · subst j
    simpa [move,hi] using (hm i).trans (K.adj_comm v i)
  simpa [move,hi,hj,H0] using H i j hi hj

private theorem obstacle (R : Fin n → Fin n) (hr : ∀ i, i ≤ R i)
    (tri : ∃ i j k, i < j ∧ j < k ∧ k ≤ R i ∧ k ≤ R j)
    (ch : choices n ok = true) : ∃ v, test (matrix R) v = true := by
  have ho := choices_sound n ok ch R hr
  have ht : tr R = true := by
    obtain ⟨i,j,k,hi,hj,hk,hl⟩ := tri
    refine List.any_eq_true.mpr ⟨i,List.mem_finRange _, ?_⟩
    refine List.any_eq_true.mpr ⟨j,List.mem_finRange _, ?_⟩
    simp only [hi, decide_true, Bool.true_and]
    exact List.any_eq_true.mpr ⟨k,List.mem_finRange _, by simp [hj,hk,hl]⟩
  simpa [ok,ht,List.any_eq_true] using ho

private theorem force (E : MatrixB n) (v : Fin n) (ht : test E v = true)
    (G K : SimpleGraph (Fin n)) (H0 : ∀ i j, E i j = true ↔ G.Adj i j)
    (H : ∀ x y, x ≠ v → y ≠ v → (G.Adj x y ↔ K.Adj x y))
    (diff : ∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
       ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z))
    (hne : ¬ Nonempty (G ≃g K))
    (σ : Equiv.Perm (Fin n)) (fix : σ v = v)
    (he : ∀ x, G.degree x = K.degree (σ x) ∧ ∀ d, hist G x d = hist K (σ x) d) :
    False := by
  have ev := he v
  rw [fix] at ev
  obtain ⟨a,b,hp,hm⟩ := collapse G K v H diff hne ev.1 ev.2 E H0 ht
  obtain ⟨x,hx⟩ := (test_props E v ht).2 (a,b) hp
  obtain ⟨y,rfl⟩ := σ.surjective x
  apply hx y
  rw [profile_val hm, profile_val H0, (he y).1]
  simp only [(he y).2]

private theorem encoded (R : Fin n → Fin n) (i j : Fin n) :
    matrix R i j = true ↔
      (SimpleGraph.fromRel (fun x y => (x < y ∧ y ≤ R x) ∨ (y < x ∧ x ≤ R y))).Adj i j := by
  simp only [matrix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    SimpleGraph.fromRel_adj]
  constructor
  · rintro (h | h)
    · exact ⟨h.1.ne, Or.inl (Or.inl h)⟩
    · exact ⟨h.1.ne.symm, Or.inl (Or.inr h)⟩
  · rintro ⟨_,h|h⟩
    · exact h
    · exact h.symm

private theorem all6 (f : Fin 6 → Bool)
    (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true)
    (h4 : f 4 = true) (h5 : f 5 = true) :
    (List.finRange 6).all f = true := by
  rw [List.all_eq_true]
  intro x _
  fin_cases x <;> assumption

private theorem all7 (f : Fin 7 → Bool)
    (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true)
    (h4 : f 4 = true) (h5 : f 5 = true) (h6 : f 6 = true) :
    (List.finRange 7).all f = true := by
  rw [List.all_eq_true]
  intro x _
  fin_cases x <;> assumption

set_option maxHeartbeats 1500000 in
private theorem run4 : choices 4 ok = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem run5 : choices 5 ok = true := by decide +kernel
set_option maxHeartbeats 1900000 in
private theorem c0 : six 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c1 : six 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c2 : six 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c3 : six 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c4 : six 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c5 : six 5 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c00 : seven 0 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c01 : seven 0 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c02 : seven 0 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c03 : seven 0 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c04 : seven 0 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c05 : seven 0 5 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c10 : seven 1 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c11 : seven 1 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c12 : seven 1 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c13 : seven 1 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c14 : seven 1 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c15 : seven 1 5 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c20 : seven 2 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c21 : seven 2 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c22 : seven 2 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c23 : seven 2 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c24 : seven 2 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c25 : seven 2 5 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c30 : seven 3 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c31 : seven 3 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c32 : seven 3 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c33 : seven 3 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c34 : seven 3 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c35 : seven 3 5 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c40 : seven 4 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c41 : seven 4 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c42 : seven 4 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c43 : seven 4 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c44 : seven 4 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c45 : seven 4 5 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c50 : seven 5 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c51 : seven 5 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c52 : seven 5 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c53 : seven 5 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c54 : seven 5 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c55 : seven 5 5 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c60 : seven 6 0 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c61 : seven 6 1 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c62 : seven 6 2 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c63 : seven 6 3 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c64 : seven 6 4 = true := by decide +kernel

set_option maxHeartbeats 1900000 in
private theorem c65 : seven 6 5 = true := by decide +kernel

private theorem run6 : choices 6 ok = true :=
  all6 six c0 c1 c2 c3 c4 c5

private theorem run7 : choices 7 ok = true :=
  all7 (fun a => (List.finRange 6).all (seven a))
    (all6 (seven 0) c00 c01 c02 c03 c04 c05)
    (all6 (seven 1) c10 c11 c12 c13 c14 c15)
    (all6 (seven 2) c20 c21 c22 c23 c24 c25)
    (all6 (seven 3) c30 c31 c32 c33 c34 c35)
    (all6 (seven 4) c40 c41 c42 c43 c44 c45)
    (all6 (seven 5) c50 c51 c52 c53 c54 c55)
    (all6 (seven 6) c60 c61 c62 c63 c64 c65)

private theorem exhaustive (k : Nat) (lo : 4 ≤ k) (hi : k ≤ 7) : choices k ok = true := by
  interval_cases k
  · exact run4
  · exact run5
  · exact run6
  · exact run7

private theorem degree_irrel (G : SimpleGraph (Fin n)) (x : Fin n)
    {f g : Fintype (G.neighborSet x)} : @SimpleGraph.degree _ G x f = @SimpleGraph.degree _ G x g := by
  rw [Subsingleton.elim f g]

end Reattach

open Reattach

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro n hl hu R hr
  dsimp only
  intro _ _ tri moves
  obtain ⟨v, hv⟩ := obstacle R hr tri (exhaustive n hl hu)
  obtain ⟨K,hoff,hdiff,hne,σ,hσ,hs,_,_⟩ := moves v
  refine Reattach.force _ v hv _ K (encoded R) hoff hdiff hne σ hσ ?_
  intro x
  exact ⟨(degree_irrel _ _).trans (hs x).1, (hs x).2⟩
