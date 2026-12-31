import OMAStatements.S_mo_471961_c2
import Mathlib

namespace OMA.P_mo_471961_c2
open OMA.S_mo_471961_c2
open scoped Pointwise

/-- A sum of k elements of A lies in kA. -/
lemma sum_mem_kSum {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    ∀ s : Multiset G, (∀ x ∈ s, x ∈ A) → s.sum ∈ kSum A (Multiset.card s) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp [kSum]
  | cons a s ih =>
    intro h
    have h1 : s.sum ∈ kSum A (Multiset.card s) :=
      ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have h2 : a ∈ A := h a (Multiset.mem_cons_self a s)
    have h3 : (a ::ₘ s).sum = s.sum + a := by rw [Multiset.sum_cons, add_comm]
    rw [h3, Multiset.card_cons]
    exact Finset.add_mem_add h1 h2

/-- The matrices that send a fixed non-zero vector z to 0 are a p^n-th of all matrices. -/
lemma card_ker (p N n : ℕ) [Fact p.Prime] (z : Fin N → ZMod p) (hz : z ≠ 0) :
    (Finset.univ.filter
      (fun M : Matrix (Fin n) (Fin N) (ZMod p) => M.mulVec z = 0)).card * p ^ n = p ^ (n * N) := by
  classical
  let φ : Matrix (Fin n) (Fin N) (ZMod p) →+ (Fin n → ZMod p) :=
    AddMonoidHom.mk' (fun M => M.mulVec z) (fun a b => Matrix.add_mulVec a b z)
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz (funext h)
  have hsurj : Function.Surjective φ := by
    intro w
    refine ⟨Matrix.of fun i j' => if j' = j then w i * (z j)⁻¹ else 0, ?_⟩
    funext i
    show (Matrix.of fun i j' => if j' = j then w i * (z j)⁻¹ else 0).mulVec z i = w i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
      rw [mul_assoc, inv_mul_cancel₀ hj, mul_one]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have h1 : Nat.card φ.ker * φ.ker.index = Nat.card (Matrix (Fin n) (Fin N) (ZMod p)) :=
    AddSubgroup.card_mul_index φ.ker
  have h2 : φ.ker.index = p ^ n := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj]
    rw [Nat.card_congr (AddSubgroup.topEquiv (G := Fin n → ZMod p)).toEquiv]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have h3 : Nat.card (Matrix (Fin n) (Fin N) (ZMod p)) = p ^ (n * N) := by
    simp only [Matrix, Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  have h4 : Nat.card φ.ker = (Finset.univ.filter
      (fun M : Matrix (Fin n) (Fin N) (ZMod p) => M.mulVec z = 0)).card := by
    have e : (φ.ker : Type) ≃ {M : Matrix (Fin n) (Fin N) (ZMod p) // M.mulVec z = 0} :=
      Equiv.subtypeEquivRight fun M => Iff.rfl
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← h4, ← h2, h1, h3]

/-- If |D| ≤ p^n and 0 is in D, some matrix sends no non-zero element of D to 0. -/
lemma exists_matrix (p N n : ℕ) [Fact p.Prime] (D : Finset (Fin N → ZMod p))
    (h0 : (0 : Fin N → ZMod p) ∈ D) (hD : D.card ≤ p ^ n) :
    ∃ M : Matrix (Fin n) (Fin N) (ZMod p), ∀ z ∈ D, z ≠ 0 → M.mulVec z ≠ 0 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_contra hcon
  push_neg at hcon
  let K : (Fin N → ZMod p) → Finset (Matrix (Fin n) (Fin N) (ZMod p)) := fun z =>
    Finset.univ.filter (fun M : Matrix (Fin n) (Fin N) (ZMod p) => M.mulVec z = 0)
  have hcover : (Finset.univ : Finset (Matrix (Fin n) (Fin N) (ZMod p))) ⊆
      (D.erase 0).biUnion K := by
    intro M _
    obtain ⟨z, hz, hz0, hMz⟩ := hcon M
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hz0, hz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMz⟩⟩
  have h1 : (Finset.univ : Finset (Matrix (Fin n) (Fin N) (ZMod p))).card ≤
      ∑ z ∈ D.erase 0, (K z).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have h2 : (Finset.univ : Finset (Matrix (Fin n) (Fin N) (ZMod p))).card = p ^ (n * N) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    simp only [Matrix, Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  have h3 : (∑ z ∈ D.erase 0, (K z).card) * p ^ n = (D.card - 1) * p ^ (n * N) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun z hz => card_ker p N n z (Finset.mem_erase.mp hz).1)]
    rw [Finset.sum_const, Finset.card_erase_of_mem h0, smul_eq_mul]
  have h4 : p ^ (n * N) * p ^ n ≤ (D.card - 1) * p ^ (n * N) := by
    rw [← h3, ← h2]
    exact Nat.mul_le_mul_right _ h1
  have h5 : 0 < p ^ (n * N) := pos_of_ne_zero (pow_ne_zero _ hp.ne')
  have h6 : p ^ n ≤ D.card - 1 := by
    rw [mul_comm] at h4
    exact Nat.le_of_mul_le_mul_right h4 h5
  have h7 : 0 < D.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

/-- The first part: the lemma for every n. -/
lemma part1 (p N k : ℕ) (C : ℝ) (A : Finset (Fin N → ZMod p)) (hp : p.Prime) (hk : 1 ≤ k)
    (hA : A.Nonempty) (hD : ((kSum A k - kSum A k).card : ℝ) ≤ C * A.card)
    (n : ℕ) (hn : IsLeast {m : ℕ | C * A.card ≤ (p : ℝ) ^ m} n) :
    ∃ (B : Set (Fin n → ZMod p)) (f : (Fin N → ZMod p) → (Fin n → ZMod p)),
      IsAddFreimanIso k (A : Set (Fin N → ZMod p)) B f := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a0, ha0⟩ := hA
  have hcard : (kSum A k - kSum A k).card ≤ p ^ n := by
    have h1 : C * A.card ≤ (p : ℝ) ^ n := hn.1
    have h2 : ((kSum A k - kSum A k).card : ℝ) ≤ (p : ℝ) ^ n := le_trans hD h1
    exact_mod_cast h2
  -- sums of k elements of A
  have hsum : ∀ s : Multiset (Fin N → ZMod p), (∀ x ∈ s, x ∈ A) → Multiset.card s = k →
      s.sum ∈ kSum A k := by
    intro s hs hc
    rw [← hc]
    exact sum_mem_kSum A s hs
  have hrep : ∀ x : Fin N → ZMod p, x ∈ Multiset.replicate k a0 → x ∈ A := by
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    exact ha0
  have h0 : (0 : Fin N → ZMod p) ∈ kSum A k - kSum A k := by
    have h := hsum (Multiset.replicate k a0) hrep (Multiset.card_replicate k a0)
    have := Finset.sub_mem_sub h h
    rwa [sub_self] at this
  obtain ⟨M, hM⟩ := exists_matrix p N n (kSum A k - kSum A k) h0 hcard
  -- the key property of M on sums of k elements of A
  have key : ∀ s t : Multiset (Fin N → ZMod p), (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) →
      Multiset.card s = k → Multiset.card t = k →
      M.mulVecLin s.sum = M.mulVecLin t.sum → s.sum = t.sum := by
    intro s t hs ht hcs hct h
    by_contra hne
    have hmem : s.sum - t.sum ∈ kSum A k - kSum A k :=
      Finset.sub_mem_sub (hsum s hs hcs) (hsum t ht hct)
    have h1 := hM _ hmem (sub_ne_zero.mpr hne)
    apply h1
    have h2 : M.mulVecLin (s.sum - t.sum) = 0 := by rw [map_sub, h, sub_self]
    simpa [Matrix.mulVecLin_apply] using h2
  refine ⟨M.mulVecLin '' (A : Set (Fin N → ZMod p)), M.mulVecLin, ?_, ?_⟩
  · refine Set.InjOn.bijOn_image ?_
    intro a ha b hb hab
    have ha' : a ∈ A := ha
    have hb' : b ∈ A := hb
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hr : ∀ x : Fin N → ZMod p, x ∈ Multiset.replicate k' a0 → x ∈ A := by
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact ha0
    have := key (a ::ₘ Multiset.replicate k' a0) (b ::ₘ Multiset.replicate k' a0)
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact ha'
        · exact hr x hx)
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hb'
        · exact hr x hx)
      (by simp) (by simp)
      (by rw [Multiset.sum_cons, Multiset.sum_cons, map_add, map_add, hab])
    rw [Multiset.sum_cons, Multiset.sum_cons] at this
    exact add_right_cancel this
  · intro s t hsA htA hs ht
    have e1 : (s.map M.mulVecLin).sum = M.mulVecLin s.sum := (map_multiset_sum _ _).symm
    have e2 : (t.map M.mulVecLin).sum = M.mulVecLin t.sum := (map_multiset_sum _ _).symm
    rw [e1, e2]
    constructor
    · intro h
      exact key s t (fun x hx => hsA hx) (fun x hx => htA hx) hs ht h
    · intro h
      rw [h]

/-- The one-point set {0} in F_2^1 with k = 1, C = 1 has n = 0. -/
lemma part2 :
    ∃ (p N k : ℕ) (C : ℝ) (A : Finset (Fin N → ZMod p)), p.Prime ∧ 1 ≤ k ∧ 1 ≤ C ∧
      A.Nonempty ∧ ((kSum A k - kSum A k).card : ℝ) ≤ C * A.card ∧
      IsLeast {m : ℕ | C * A.card ≤ (p : ℝ) ^ m} 0 := by
  refine ⟨2, 1, 1, 1, {0}, Nat.prime_two, le_rfl, le_rfl, ⟨0, by simp⟩, ?_, ?_, ?_⟩
  · have : (kSum ({0} : Finset (Fin 1 → ZMod 2)) 1 - kSum ({0} : Finset (Fin 1 → ZMod 2)) 1).card
        = 1 := by decide
    rw [this]; simp
  · simp
  · intro m _; exact Nat.zero_le m

/-- The whole space F_2^1 with k = 1, C = 2 has n = 2 > 1. -/
lemma part3 :
    ∃ (p N k : ℕ) (C : ℝ) (A : Finset (Fin N → ZMod p)), p.Prime ∧ 1 ≤ k ∧ 1 ≤ C ∧
      A.Nonempty ∧ ((kSum A k - kSum A k).card : ℝ) ≤ C * A.card ∧
      ∃ n : ℕ, IsLeast {m : ℕ | C * A.card ≤ (p : ℝ) ^ m} n ∧ N < n := by
  have hc : (Finset.univ : Finset (Fin 1 → ZMod 2)).card = 2 := by decide
  refine ⟨2, 1, 1, 2, Finset.univ, Nat.prime_two, le_rfl, by norm_num, ⟨0, by simp⟩, ?_,
    2, ⟨?_, ?_⟩, by norm_num⟩
  · have : (kSum (Finset.univ : Finset (Fin 1 → ZMod 2)) 1 -
        kSum (Finset.univ : Finset (Fin 1 → ZMod 2)) 1).card = 2 := by decide
    rw [this, hc]; norm_num
  · show (2 : ℝ) * ((Finset.univ : Finset (Fin 1 → ZMod 2)).card : ℝ) ≤ ((2 : ℕ) : ℝ) ^ 2
    rw [hc]; norm_num
  · intro m hm
    have hm' : (2 : ℝ) * ((Finset.univ : Finset (Fin 1 → ZMod 2)).card : ℝ) ≤ ((2 : ℕ) : ℝ) ^ m :=
      hm
    rw [hc] at hm'
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hm'

end OMA.P_mo_471961_c2

open OMA.P_mo_471961_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_471961_c2.main :=
  ⟨fun p N k C A hp hk _ hA hD n hn => part1 p N k C A hp hk hA hD n hn, part2, part3⟩
