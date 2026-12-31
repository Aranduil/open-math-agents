import OMAStatements.S_subgroup_membership_sl3z

-- Reduction subgroup-membership-sl3z.R1 of Is membership in a subgroup of SL(3,Z) decidable?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_subgroup_membership_sl3z_R1

open OMA.S_subgroup_membership_sl3z
open Primrec
open scoped Classical MatrixGroups

-- Both questions take arbitrary finite generator lists. A row-major tuple with
-- determinant different from one contributes the identity to the list.
-- H1 asks for a semidecision procedure for a missing column.
def H1 : Prop :=
  let M := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  let G := Matrix.SpecialLinearGroup (Fin 3) ℤ
  let readG (x : M) : G :=
    if h : (toMat x).det = 1 then (⟨toMat x, h⟩ : G) else (1 : G)
  ∀ j : Fin 3, REPred fun x : List M × ℤ × ℤ × ℤ =>
    ¬ ∃ g ∈ Subgroup.closure (readG '' {a | a ∈ x.1}), (g.val 0 j, g.val 1 j, g.val 2 j) = x.2

-- H2 concerns only the orbit of (1, 0) in the two-dimensional quotient
-- by the first basis vector, under elements fixing that vector.
def H2 : Prop :=
  let M := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  let G := Matrix.SpecialLinearGroup (Fin 3) ℤ
  let readG (x : M) : G :=
    if h : (toMat x).det = 1 then (⟨toMat x, h⟩ : G) else (1 : G)
  REPred fun x : List M × ℤ × ℤ =>
    ¬ ∃ g ∈ Subgroup.closure (readG '' {a | a ∈ x.1}),
      (∀ i, g.val i 0 = (1 : G).val i 0) ∧ (g.val 1 1, g.val 2 1) = x.2

-- Passing every congruence test on an exact flag forces a solution.
-- A finite list of cosets can therefore certify absence. Only the
-- two projected orbit obstructions need to be tested on each coset.
set_option maxHeartbeats 3000000 in
lemma geometry :
  let Col (A B : SL(3, ℤ)) (j : Fin 3) : Prop := ∀ i, A.val i j = B.val i j

  let TailEq (A B : SL(3, ℤ)) : Prop := A.val 1 1 = B.val 1 1 ∧ A.val 2 1 = B.val 2 1

  let Miss (K : Subgroup SL(3, ℤ)) (C : SL(3, ℤ)) : Prop :=
    (∃ j : Fin 3, ¬ ∃ k ∈ K, Col k C j) ∨
      ∃ r ∈ K, ∃ D : SL(3, ℤ), r * D = C ∧ Col D 1 0 ∧
        ¬ ∃ k ∈ K, Col k 1 0 ∧ TailEq k D

  let Covers (S : Set SL(3, ℤ)) (T : Set SL(3, ℤ)) (K : Subgroup SL(3, ℤ)) : Prop :=
    1 ∈ T ∧ ∀ t ∈ T, ∀ a ∈ S,
      (∃ u ∈ T, ∃ k ∈ K, a * t = u * k) ∧ (∃ u ∈ T, ∃ k ∈ K, t = a * (u * k))
  ∀ {S : Set SL(3, ℤ)}, S.Finite → ∀ B : SL(3, ℤ),
    B ∉ Subgroup.closure S ↔
      ∃ (T : Set SL(3, ℤ)) (K : Subgroup SL(3, ℤ)), T.Finite ∧ K.FG ∧ Covers S T K ∧
        ∀ t ∈ T, Miss K (t⁻¹ * B) := by
  intro Col TailEq Miss Covers
  have av (g h : SL(3, ℤ)) : (g * h).val = g.val * h.val := rfl
  have ao : (1 : SL(3, ℤ)).val = 1 := rfl

  have gInj {x y : SL(3, ℤ)} (h : x.val = y.val) : x = y := Subtype.ext h

  let U (a b c : ℤ) : SL(3, ℤ) :=
    ⟨!![1, a, c; 0, 1, b; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

  have ustep (a b c d e f : ℤ) :
      U a b c * U d e f = U (a+d) (b+e) (c+f+a * e) := by
    apply gInj
    rw [av]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

  have uone : U 0 0 0 = 1 := by
    apply gInj
    rw [ao]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

  have uinv (a b c : ℤ) : (U a b c)⁻¹ = U (-a) (-b) (a * b-c) := by
    apply inv_eq_of_mul_eq_one_right
    rw [ustep, add_neg_cancel, add_neg_cancel, show c+(a * b-c)+a * (-b)=0 by ring, uone]

  -- Each coordinate is an affine coset in the integers. Meeting every
  -- nonzero multiple lattice forces this coset to contain zero.
  have slide {P : ℤ → Prop}
      (step : ∀ a b c : ℤ, P a → P b → P c → P (a - b + c))
      (all : ∀ n : ℤ, n ≠ 0 → ∃ z, P (n * z)) : P 0 := by
    obtain ⟨a, ha⟩ := all 1 one_ne_zero
    rw [one_mul] at ha
    by_cases h : a = 0
    · exact h ▸ ha
    obtain ⟨b, hb⟩ := all (2 * a) (mul_ne_zero (by decide) h)
    have hd : a - 2 * a * b ≠ 0 := by
      rw [show a - 2 * a * b = a * (1 - 2 * b) by ring]
      exact mul_ne_zero h (by omega)
    obtain ⟨k, hk⟩ := all _ hd
    have hm (j : ℤ) : P ((a-2 * a * b) * k + (a-2 * a * b) * j) := by
      induction j using Int.induction_on with
      | zero => simpa using hk
      | succ j ih => convert step _ _ _ ha hb ih using 1; ring
      | pred j ih => convert step _ _ _ hb ha ih using 1; ring
    simpa using hm (-k)

  let Hit (H : Subgroup SL(3, ℤ)) (B : SL(3, ℤ)) (n a b c : ℤ) : Prop :=
    B * U (n * a) (n * b) (n * c) ∈ H

  have triple {H : Subgroup SL(3, ℤ)} {B : SL(3, ℤ)} {n : ℤ} {a b c d e f i j k : ℤ}
      (h : Hit H B n a b c) (h' : Hit H B n d e f) (h'' : Hit H B n i j k) :
      Hit H B n (a-d+i) (b-e+j) (c-f+k+n * (a-d) * (j-e)) := by
    have h0 := H.mul_mem (H.mul_mem h (H.inv_mem h')) h''
    unfold Hit
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, uinv, ustep] at h0
    convert h0 using 4 <;> ring

  have finer {H : Subgroup SL(3, ℤ)} {B : SL(3, ℤ)} {n : ℤ} {m a b c : ℤ} (h : Hit H B (n * m) a b c) :
      Hit H B n (m * a) (m * b) (m * c) := by
    simpa only [Hit, mul_assoc] using h

  -- Work at an arbitrary fixed level. Use its multiples to kill a,
  -- then b, then c. The cross term only affects the last coordinate.
  have squeeze {H : Subgroup SL(3, ℤ)} {B : SL(3, ℤ)} (h : ∀ m : ℤ, m ≠ 0 → ∃ a b c, Hit H B m a b c) :
      B ∈ H := by
    have s (n : ℤ) (hn : n ≠ 0) : ∃ b c, Hit H B n 0 b c := by
      apply slide (P := fun a => ∃ b c, Hit H B n a b c)
      · rintro a d i ⟨b, c, hb⟩ ⟨e, f, he⟩ ⟨j, k, hj⟩
        exact ⟨_, _, triple hb he hj⟩
      · intro m hm
        obtain ⟨a, b, c, ha⟩ := h (n * m) (mul_ne_zero hn hm)
        exact ⟨a, _, _, finer ha⟩
    have t (n : ℤ) (hn : n ≠ 0) : ∃ c, Hit H B n 0 0 c := by
      apply slide (P := fun b => ∃ c, Hit H B n 0 b c)
      · rintro b e j ⟨c, hb⟩ ⟨f, he⟩ ⟨k, hj⟩
        exact ⟨_, by simpa only [sub_zero, add_zero] using triple hb he hj⟩
      · intro m hm
        obtain ⟨b, c, hb⟩ := s (n * m) (mul_ne_zero hn hm)
        exact ⟨b, m * c, by simpa only [mul_zero] using finer hb⟩
    have z : Hit H B 1 0 0 0 := by
      apply slide (P := Hit H B 1 0 0)
      · intro c f k hc hf hk
        simpa only [sub_zero, add_zero, mul_zero, zero_mul] using triple hc hf hk
      · intro m hm
        obtain ⟨c, hc⟩ := t m hm
        exact ⟨c, by simpa only [Hit, one_mul, mul_zero] using hc⟩
    simpa only [Hit, mul_zero, uone, mul_one] using z

  have colMul {A B : SL(3, ℤ)} {j : Fin 3} (C : SL(3, ℤ)) (h : Col A B j) : Col (C * A) (C * B) j := by
    intro i
    unfold Col at h
    simp only [av, Matrix.mul_apply, h]

  have utForm {u : SL(3, ℤ)} (h : Col u 1 0) (h1 : u.val 2 1 = 0) (h2 : u.val 1 1 = 1) :
      u = U (u.val 0 1) (u.val 1 2) (u.val 0 2) := by
    have h00 : u.val 0 0 = 1 := h 0
    have h10 : u.val 1 0 = 0 := h 1
    have h20 : u.val 2 0 = 0 := h 2
    have hd := u.property
    rw [Matrix.det_fin_three, h00, h10, h20, h1, h2] at hd
    have h22 : u.val 2 2 = 1 := by simpa using hd
    apply gInj
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, h00, h10, h20, h1, h2, h22]

  -- Equality of the two projected vectors leaves just a right
  -- upper unitriangular factor.
  have flagForm {A B : SL(3, ℤ)} (ha : Col A 1 0) (hb : Col B 1 0) (he : TailEq A B) :
      ∃ a b c, A = B * U a b c := by
    let C := B⁻¹ * A
    have hC : Col C 1 0 := by
      have hh := colMul B⁻¹ (A := A) (B := B) (j := 0) (fun i => (ha i).trans (hb i).symm)
      simpa only [inv_mul_cancel] using hh
    have hI := colMul B⁻¹ hb
    rw [inv_mul_cancel, mul_one] at hI
    have h10 : (B⁻¹ : SL(3, ℤ)).val 1 0 = 0 := (hI 1).symm
    have h20 : (B⁻¹ : SL(3, ℤ)).val 2 0 = 0 := (hI 2).symm
    have h21 : C.val 2 1 = 0 := by
      have h : C.val 2 1 = (B⁻¹ * B : SL(3, ℤ)).val 2 1 := by
        simp only [C, av, Matrix.mul_apply, Fin.sum_univ_three, he.1, he.2, h20, zero_mul]
      rw [h, inv_mul_cancel]
      rfl
    have h11 : C.val 1 1 = 1 := by
      have h : C.val 1 1 = (B⁻¹ * B : SL(3, ℤ)).val 1 1 := by
        simp only [C, av, Matrix.mul_apply, Fin.sum_univ_three, he.1, he.2, h10, zero_mul]
      rw [h, inv_mul_cancel]
      rfl
    refine ⟨C.val 0 1, C.val 1 2, C.val 0 2, ?_⟩
    exact (mul_inv_cancel_left B A).symm.trans (congrArg (B * ·) (utForm hC h21 h11))

  have missSound {K : Subgroup SL(3, ℤ)} {C : SL(3, ℤ)} (h : Miss K C) : C ∉ K := by
    intro hc
    rcases h with ⟨j, hj⟩|⟨r, hr, D, eq, hD, hno⟩
    · exact hj ⟨C, hc, fun _ => rfl⟩
    · have hd : D ∈ K := by
        simpa only [← eq, inv_mul_cancel_left] using K.mul_mem (K.inv_mem hr) hc
      exact hno ⟨D, hd, hD, rfl, rfl⟩

  have noMiss {K : Subgroup SL(3, ℤ)} {C : SL(3, ℤ)} (h : ¬Miss K C) :
      (∀ j, ∃ k ∈ K, Col k C j) ∧ ∃ a b c, C * U a b c ∈ K := by
    have hc : ∀ j, ∃ k ∈ K, Col k C j := by
      intro j
      by_contra hn
      exact h (Or.inl ⟨j, hn⟩)
    refine ⟨hc, ?_⟩
    obtain ⟨r, hr, er⟩ := hc 0
    let D := r⁻¹ * C
    have he : r * D = C := mul_inv_cancel_left r C
    have hd : Col D 1 0 := by
      have hx := colMul r⁻¹ er
      rw [inv_mul_cancel] at hx
      exact fun i => (hx i).symm
    have hk : ∃ k ∈ K, Col k 1 0 ∧ TailEq k D := by
      by_contra hn
      exact h (Or.inr ⟨r, hr, D, he, hd, hn⟩)
    obtain ⟨k, hk, ek, ek'⟩ := hk
    obtain ⟨a, b, c, hk'⟩ := flagForm ek hd ek'
    exact ⟨a, b, c, by rw [← he, mul_assoc, ← hk']; exact K.mul_mem hr hk⟩

  have covered {S T : Set SL(3, ℤ)} {K : Subgroup SL(3, ℤ)} (h : Covers S T K)
      {B : SL(3, ℤ)} (hb : B ∈ Subgroup.closure S) : ∃ t ∈ T, ∃ k ∈ K, B = t * k := by
    induction hb using Subgroup.closure_induction_left with
    | one => exact ⟨1, h.1, 1, K.one_mem, (one_mul _).symm⟩
    | mul_left a ha b _ ih =>
      obtain ⟨t, ht, k, hk, rfl⟩ := ih
      obtain ⟨u, hu, f, hf, he⟩ := (h.2 t ht a ha).1
      exact ⟨u, hu, f * k, K.mul_mem hf hk, by rw [← mul_assoc, he, mul_assoc]⟩
    | inv_mul_cancel a ha b _ ih =>
      obtain ⟨t, ht, k, hk, rfl⟩ := ih
      obtain ⟨u, hu, f, hf, he⟩ := (h.2 t ht a ha).2
      exact ⟨u, hu, f * k, K.mul_mem hf hk, by rw [← mul_assoc, he, inv_mul_cancel_left, mul_assoc]⟩

  -- For completeness choose the kernel of the finite image on the
  -- generated subgroup. Schreier gives a finite generating set.
  have finiteCover {F : Type} [Group F] [Finite F] (φ : SL(3, ℤ) →* F)
      {S : Set SL(3, ℤ)} (hf : S.Finite) :
      ∃ (T : Set SL(3, ℤ)) (K : Subgroup SL(3, ℤ)), T.Finite ∧ K.FG ∧ Covers S T K ∧
        T ⊆ Subgroup.closure S ∧ K ≤ Subgroup.closure S ∧ ∀ k ∈ K, φ k = 1 := by
    classical
    let H := Subgroup.closure S
    have hH : H.FG := H.fg_iff.mpr ⟨S, rfl, hf⟩
    let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
    let N := (φ.comp H.subtype).ker
    let K := N.map H.subtype
    have hn : N.FG := (Group.fg_iff_subgroup_fg N).mp (Subgroup.fg_of_index_ne_zero N)
    have hk : K.FG := by
      obtain ⟨s, hs, hfs⟩ := N.fg_iff.mp hn
      exact K.fg_iff.mpr ⟨H.subtype '' s, by rw [← MonoidHom.map_closure, hs], hfs.image _⟩
    let R : Set F := φ '' (H : Set SL(3, ℤ))
    have pick (x : R) : ∃ t ∈ H, φ t = x.val := x.property
    choose f hf' ef using pick
    let T : Set SL(3, ℤ) := insert 1 (Set.range f)
    have ht : T ⊆ H := by
      rintro t (rfl|⟨x, rfl⟩)
      · exact H.one_mem
      · exact hf' x
    have rep (x : SL(3, ℤ)) (hx : x ∈ H) : ∃ u ∈ T, ∃ k ∈ K, x = u * k := by
      let y : R := ⟨φ x, x, hx, rfl⟩
      have he : φ (f y) = φ x := ef y
      refine ⟨f y, Set.mem_insert_of_mem _ (Set.mem_range_self y), (f y)⁻¹ * x, ?_,
        (mul_inv_cancel_left _ _).symm⟩
      apply Subgroup.mem_map.mpr
      refine ⟨⟨_, H.mul_mem (H.inv_mem (hf' y)) hx⟩, ?_, rfl⟩
      change φ ((f y)⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    refine ⟨T, K, (Set.finite_range f).insert 1, hk, ⟨Set.mem_insert _ _, ?_⟩, ht,
      Subgroup.map_subtype_le N, ?_⟩
    · intro t hmt a ha
      have hma : a ∈ H := Subgroup.subset_closure ha
      refine ⟨rep _ (H.mul_mem hma (ht hmt)), ?_⟩
      obtain ⟨u, hu, k, hk', he⟩ := rep _ (H.mul_mem (H.inv_mem hma) (ht hmt))
      exact ⟨u, hu, k, hk', by rw [← he, mul_inv_cancel_left]⟩
    · intro k h
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp h
      exact (MonoidHom.mem_ker.mp hx)

  have coverCriterion {S : Set SL(3, ℤ)} (hs : S.Finite) (B : SL(3, ℤ)) :
      B ∉ Subgroup.closure S ↔
        ∃ (T : Set SL(3, ℤ)) (K : Subgroup SL(3, ℤ)), T.Finite ∧ K.FG ∧ Covers S T K ∧
          ∀ t ∈ T, Miss K (t⁻¹ * B) := by
    constructor
    · contrapose!
      intro h
      apply squeeze
      intro n hn
      let m := n.natAbs
      let _ : NeZero m := ⟨Int.natAbs_ne_zero.mpr hn⟩
      let φ := Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod m))
      obtain ⟨T, K, ht, hk, hc, hT, hK, hφ⟩ := finiteCover φ hs
      obtain ⟨t, ht', hx⟩ := h T K ht hk hc
      let C := t⁻¹ * B
      obtain ⟨cols, a, b, c, hk'⟩ := noMiss hx
      -- The individual column matches can use different elements.
      -- They still force C to reduce to the identity in every column.
      have ec : φ C = 1 := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        obtain ⟨k, hk0, he⟩ := cols j
        rw [← hφ k hk0, Matrix.SpecialLinearGroup.map_apply_coe,
          Matrix.SpecialLinearGroup.map_apply_coe]
        change (Int.castRingHom (ZMod m)) (C.val i j) = (Int.castRingHom (ZMod m)) (k.val i j)
        exact congrArg _ (he i).symm
      have eu : φ (U a b c) = 1 := by
        have h0 := hφ _ hk'
        rw [map_mul, show φ (t⁻¹ * B) = 1 from ec, one_mul] at h0
        exact h0
      have hd (i j : Fin 3) (hij : i ≠ j) : n ∣ (U a b c).val i j := by
        have he := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) (ZMod m) => g.val i j) eu
        change ((U a b c).val i j : ZMod m) = (1 : Matrix (Fin 3) (Fin 3) (ZMod m)) i j at he
        rw [Matrix.one_apply_ne hij] at he
        have dx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp he
        rwa [show (m : ℤ) = |n| from Int.natCast_natAbs n, abs_dvd] at dx
      obtain ⟨u, hu⟩ : n ∣ a := hd 0 1 (by decide)
      obtain ⟨v, hv⟩ : n ∣ b := hd 1 2 (by decide)
      obtain ⟨w, hw⟩ : n ∣ c := hd 0 2 (by decide)
      refine ⟨u, v, w, ?_⟩
      unfold Hit
      rw [← hu, ← hv, ← hw]
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using
        (Subgroup.closure S).mul_mem (hT ht') (hK hk')
    · rintro ⟨T, K, _, _, hc, hm⟩ hb
      obtain ⟨t, ht, k, hk, rfl⟩ := covered hc hb
      exact missSound (hm t ht) (by simpa only [inv_mul_cancel_left] using hk)
  exact fun {_} h b => coverCriterion h b

-- Encode integer arithmetic using pairs of natural numbers.
lemma encN (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  rfl

lemma encNeg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  rfl

lemma posPR : Primrec Int.toNat := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
    (nat_div.comp Primrec.encode (const 2)) (const 0)).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change (if Encodable.encode (n : ℤ) % 2 = 0 then Encodable.encode (n : ℤ) / 2 else 0) = n
    rw [encN]
    split <;> omega
  | negSucc n =>
    simp only [encNeg, Int.toNat_negSucc]
    split <;> omega

lemma negPR : Primrec fun z : ℤ => (-z).toNat := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
    (const 0) (Primrec.succ.comp (nat_div.comp Primrec.encode (const 2)))).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change (if Encodable.encode (n : ℤ) % 2 = 0 then 0 else _ ) = (-(n : ℤ)).toNat
    rw [encN]
    split <;> omega
  | negSucc n =>
    simp only [encNeg]
    split <;> omega

lemma diffPR : Primrec₂ fun a b : ℕ => (a : ℤ) - b := by
  change Primrec (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
  apply Primrec.encode_iff.mp
  refine (Primrec.ite (nat_le.comp snd fst)
    (nat_mul.comp (const 2) (nat_sub.comp fst snd))
    (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))).of_eq ?_
  rintro ⟨a, b⟩
  dsimp
  cases h : (a : ℤ) - b with
  | ofNat n =>
    change (a : ℤ) - b = (n : ℤ) at h
    rw [show Int.ofNat n = (n : ℤ) from rfl, encN]
    split <;> omega
  | negSucc n =>
    rw [encNeg]
    split <;> omega

section
variable {α : Type} [Primcodable α] {f g : α → ℤ}

lemma padd (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x := by
  refine (diffPR.comp (nat_add.comp (posPR.comp hf) (posPR.comp hg))
    (nat_add.comp (negPR.comp hf) (negPR.comp hg))).of_eq ?_
  intro x
  omega

lemma psub (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x - g x := by
  refine (diffPR.comp (nat_add.comp (posPR.comp hf) (negPR.comp hg))
    (nat_add.comp (negPR.comp hf) (posPR.comp hg))).of_eq ?_
  intro x
  omega

lemma pmul (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x := by
  refine (diffPR.comp
    (nat_add.comp (nat_mul.comp (posPR.comp hf) (posPR.comp hg))
      (nat_mul.comp (negPR.comp hf) (negPR.comp hg)))
    (nat_add.comp (nat_mul.comp (posPR.comp hf) (negPR.comp hg))
      (nat_mul.comp (negPR.comp hf) (posPR.comp hg)))).of_eq ?_
  intro x
  push_cast
  have h (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  linear_combination (g x) * h (f x) + ((f x).toNat - ((-(f x)).toNat : ℤ)) * h (g x)
end

-- Enumerate finite witnesses. A common time bound suffices for a
-- finite conjunction of semidecisions, even when the list varies.
lemma exPR {α β : Type} [Primcodable α] [Denumerable β] {P : α → β → Prop}
    (h : PrimrecRel P) : REPred fun x => ∃ b, P x b := by
  classical
  have hc : Computable₂ fun x n => if P x (Denumerable.ofNat β n) then some () else none :=
    (Primrec.ite (h.comp fst ((Primrec.ofNat β).comp snd)) (const (some ())) (const none)).to_comp
  refine (Partrec.rfindOpt hc).dom_re.of_eq ?_
  intro x
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, u, hu⟩
    refine ⟨Denumerable.ofNat β n, ?_⟩
    by_contra hno
    simp [hno] at hu
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, (), by simp [Denumerable.ofNat_encode, hb]⟩

section
variable {α β : Type} [Primcodable α] {p q : α → Prop}

lemma approxRE (hp : REPred p) :
    ∃ R : α → ℕ → Prop, PrimrecRel R ∧ (∀ a, p a ↔ ∃ n, R a n) ∧
      (∀ a n m, n ≤ m → R a n → R a m) := by
  unfold REPred Partrec at hp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp
  refine ⟨fun a n => Encodable.encode () ∈ Nat.Partrec.Code.evaln n c (Encodable.encode a),
    Primrec.eq.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((snd.pair (const c)).pair (Primrec.encode.comp fst))) (const _), ?_, ?_⟩
  · intro a
    rw [← Nat.Partrec.Code.evaln_complete, hc]
    simp [Encodable.encodek, Part.mem_assert_iff]
    exact fun _ => ⟨(), rfl⟩
  · intro a n m h
    exact Nat.Partrec.Code.evaln_mono h

lemma rAnd (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by
  obtain ⟨R, hr, er, _⟩ := approxRE hp
  obtain ⟨S, hs, es, _⟩ := approxRE hq
  have h : PrimrecRel fun a (b : ℕ × ℕ) => R a b.1 ∧ S a b.2 :=
    (hr.comp fst (fst.comp snd)).and (hs.comp fst (snd.comp snd))
  exact (exPR h).of_eq fun a => by simp [er, es, Prod.exists, exists_and_left, exists_and_right]

lemma rOr (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨R, hr, er, _⟩ := approxRE hp
  obtain ⟨S, hs, es, _⟩ := approxRE hq
  have h : PrimrecRel fun a b => R a b ∨ S a b := (hr.comp fst snd).or (hs.comp fst snd)
  exact (exPR h).of_eq fun a => by simp [er, es, exists_or]

lemma rComp [Primcodable β] (hp : REPred p) {f : β → α} (hf : Primrec f) :
    REPred fun b => p (f b) := by
  unfold REPred at *
  exact hp.comp hf.to_comp

lemma rEx [Denumerable β] {P : α → β → Prop} (h : REPred fun x : α × β => P x.1 x.2) :
    REPred fun a => ∃ b, P a b := by
  obtain ⟨R, hr, er, _⟩ := approxRE h
  have h0 : PrimrecRel fun a (b : β × ℕ) => R (a, b.1) b.2 :=
    hr.comp (fst.pair (fst.comp snd)) (snd.comp snd)
  exact (exPR h0).of_eq fun a => by
    rw [Prod.exists]
    exact exists_congr fun b => (er (a, b)).symm

lemma rAll [Primcodable β] {P : α → β → Prop}
    (h : REPred fun x : α × β => P x.1 x.2) {L : α → List β} (hl : Primrec L) :
    REPred fun a => ∀ b ∈ L a, P a b := by
  obtain ⟨R, hr, er, mr⟩ := approxRE h
  have hb : PrimrecRel fun b (a : α × ℕ) => R (a.1, b) a.2 :=
    hr.comp ((fst.comp snd).pair fst) (snd.comp snd)
  have h0 : PrimrecRel fun a n => ∀ b ∈ L a, R (a, b) n :=
    hb.forall_mem_list.comp (hl.comp fst) Primrec.id
  refine (exPR h0).of_eq ?_
  intro a
  constructor
  · rintro ⟨n, hn⟩ b hmem
    exact (er (a, b)).mpr ⟨n, hn b hmem⟩
  · intro ha
    generalize L a = l at *
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons b l ih =>
      obtain ⟨n, hn⟩ := (er (a, b)).mp (ha b List.mem_cons_self)
      obtain ⟨m, hm⟩ := ih (fun t ht => ha t (List.mem_cons_of_mem _ ht))
      exact ⟨max n m, List.forall_mem_cons.mpr
        ⟨mr _ _ _ (le_max_left _ _) hn, fun t ht => mr _ _ _ (le_max_right _ _) (hm t ht)⟩⟩
end

set_option maxHeartbeats 5000000 in
lemma algorithm (h1 : H1) (h2 : H2) : ComputablePred Member := by
  let M := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  let X := List M × M
  let G := Matrix.SpecialLinearGroup (Fin 3) ℤ

  -- Work on tuples throughout the searches.
  let Mat := Matrix (Fin 3) (Fin 3) ℤ

  let tup (a : Mat) : M :=
    (a 0 0, a 0 1, a 0 2, a 1 0, a 1 1, a 1 2, a 2 0, a 2 1, a 2 2)

  have back (a : Mat) : toMat (tup a) = a := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

  have entry (i j : Fin 3) : Primrec fun x : M => toMat x i j := by
    fin_cases i <;> fin_cases j
    · exact fst
    · exact fst.comp snd
    · exact fst.comp (snd.comp snd)
    · exact fst.comp (snd.comp (snd.comp snd))
    · exact fst.comp (snd.comp (snd.comp (snd.comp snd)))
    · exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
    · exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
    · exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
    · exact snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))

  have pack {α : Type} [Primcodable α] {f : α → Mat}
      (hf : ∀ i j, Primrec fun x => f x i j) : Primrec fun x => tup (f x) :=
    (hf 0 0).pair ((hf 0 1).pair ((hf 0 2).pair ((hf 1 0).pair ((hf 1 1).pair
      ((hf 1 2).pair ((hf 2 0).pair ((hf 2 1).pair (hf 2 2))))))))

  let prodM (u v : M) := tup (toMat u * toMat v)

  have prodPR : Primrec₂ prodM := by
    refine pack (f := fun p : M × M => toMat p.1 * toMat p.2) ?_
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact padd (padd (pmul ((entry i 0).comp fst) ((entry 0 j).comp snd))
      (pmul ((entry i 1).comp fst) ((entry 1 j).comp snd)))
        (pmul ((entry i 2).comp fst) ((entry 2 j).comp snd))

  have detPR : Primrec fun x : M => (toMat x).det := by
    simp only [Matrix.det_fin_three]
    exact psub (padd (padd (psub (psub
      (pmul (pmul (entry 0 0) (entry 1 1)) (entry 2 2))
      (pmul (pmul (entry 0 0) (entry 1 2)) (entry 2 1)))
      (pmul (pmul (entry 0 1) (entry 1 0)) (entry 2 2)))
      (pmul (pmul (entry 0 1) (entry 1 2)) (entry 2 0)))
      (pmul (pmul (entry 0 2) (entry 1 0)) (entry 2 1)))
      (pmul (pmul (entry 0 2) (entry 1 1)) (entry 2 0))

  let Valid (a : M) : Prop := (toMat a).det = 1

  -- A letter is a listed generator or a certified right inverse.
  let Letter (a b : M) : Prop := a = b ∨ prodM a b = tup 1

  let Cert (x : X) (w : List M) : Prop :=
    ((∀ a ∈ x.1, Valid a) ∧ Valid x.2) ∧
      (∀ b ∈ w, ∃ a ∈ x.1, Letter a b) ∧ w.foldr prodM (tup 1) = x.2

  have validPR : PrimrecPred Valid := Primrec.eq.comp detPR (const 1)

  have letterPR : PrimrecRel Letter := by
    unfold PrimrecRel Letter
    exact (Primrec.eq.comp fst snd).or (Primrec.eq.comp (prodPR.comp fst snd) (const _))

  have wordPR : Primrec fun w : List M => w.foldr prodM (tup 1) := by
    exact list_foldr (h := fun _ : List M => fun p : M × M => prodM p.1 p.2) Primrec.id
      (const (tup 1)) (prodPR.comp (fst.comp snd) (snd.comp snd))

  have certPR : PrimrecRel Cert := by
    unfold PrimrecRel Cert
    exact ((validPR.forall_mem_list.comp (fst.comp fst)).and
      (validPR.comp (snd.comp fst))).and
        ((letterPR.exists_mem_list.swap.forall_mem_list.comp snd (fst.comp fst)).and
          (Primrec.eq.comp (wordPR.comp snd) (snd.comp fst)))

  let gens (L : List M) (hl : ∀ a ∈ L, Valid a) : Set G :=
    {g | ∃ a, ∃ h : a ∈ L, g = (⟨toMat a, hl a h⟩ : G)}

  have av (g h : G) : (g * h).val = g.val * h.val := rfl
  have ao : (1 : G).val = 1 := rfl

  have unpackProd (x y : M) : toMat (prodM x y) = toMat x * toMat y :=
    back _

  have matInj {x y : M} (h : toMat x = toMat y) : x = y := congrArg tup h

  have gInj {x y : G} (h : x.val = y.val) : x = y := Subtype.ext h

  have certSound (L : List M) (hl : ∀ a ∈ L, Valid a) (w : List M)
      (hw : ∀ b ∈ w, ∃ a ∈ L, Letter a b) :
      ∃ g ∈ Subgroup.closure (gens L hl), g.val = toMat (w.foldr prodM (tup 1)) := by
    induction w with
    | nil => exact ⟨1, Subgroup.one_mem _, (back _).symm⟩
    | cons b w ih =>
      obtain ⟨a, ha, hab⟩ := hw b List.mem_cons_self
      obtain ⟨g, hg, eg⟩ := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
      let u : G := ⟨toMat a, hl a ha⟩
      have hu : u ∈ Subgroup.closure (gens L hl) := Subgroup.subset_closure ⟨a, ha, rfl⟩
      simp only [List.foldr_cons, unpackProd, ← eg]
      rcases hab with e|e
      · subst b
        exact ⟨u * g, Subgroup.mul_mem _ hu hg, rfl⟩
      · have hb : u.val * toMat b = 1 := by
          simpa only [unpackProd, back] using congrArg toMat e
        have hi : (u⁻¹ : G).val = toMat b := by
          calc
            _ = (u⁻¹ : G).val * (u.val * toMat b) := by rw [hb, mul_one]
            _ = toMat b := by rw [← mul_assoc, ← av, inv_mul_cancel, ao, one_mul]
        exact ⟨u⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hg, by rw [av, hi]⟩

  have certComplete (L : List M) (hl : ∀ a ∈ L, Valid a)
      (g : G) (hg : g ∈ Subgroup.closure (gens L hl)) :
      ∃ w : List M, (∀ b ∈ w, ∃ a ∈ L, Letter a b) ∧
        toMat (w.foldr prodM (tup 1)) = g.val := by
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨[], by simp, back _⟩
    | mul_left u hu v _ ih =>
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨w, hw, he⟩ := ih
      refine ⟨a :: w, List.forall_mem_cons.mpr ⟨⟨a, ha, Or.inl rfl⟩, hw⟩, ?_⟩
      rw [List.foldr_cons, unpackProd, he]
      rfl
    | inv_mul_cancel u hu v _ ih =>
      obtain ⟨a, ha, heq⟩ := hu
      have ea : toMat a = u.val := by rw [heq]
      obtain ⟨w, hw, he⟩ := ih
      refine ⟨tup (u⁻¹ : G).val :: w,
        List.forall_mem_cons.mpr ⟨⟨a, ha, Or.inr ?_⟩, hw⟩, ?_⟩
      · unfold prodM
        rw [ea, back, ← av, mul_inv_cancel, ao]
      · rw [List.foldr_cons, unpackProd, back, he, av]

  have certIff (x : X) : Member x ↔ ∃ w, Cert x w := by
    constructor
    · rintro ⟨hl, hb, hg⟩
      obtain ⟨w, hw, he⟩ := certComplete x.1 hl ⟨_, hb⟩ hg
      exact ⟨w, ⟨hl, hb⟩, hw, matInj he⟩
    · rintro ⟨w, ⟨hl, hb⟩, hw, he⟩
      obtain ⟨g, hg, eg⟩ := certSound x.1 hl w hw
      rw [he] at eg
      refine ⟨hl, hb, ?_⟩
      have e : g = (⟨toMat x.2, hb⟩ : G) := gInj eg
      exact e ▸ hg

  have positive : REPred Member :=
    (exPR certPR).of_eq fun x => (certIff x).symm

  -- Read malformed generators as the identity in the two orbit searches.
  let tag (g : G) : M := tup g.val

  let readG (x : M) : G := if h : Valid x then (⟨toMat x, h⟩ : G) else (1 : G)

  let asSet (L : List M) : Set G := readG '' {a | a ∈ L}

  let groupOf (L : List M) := Subgroup.closure (asSet L)

  have readTag (g : G) : readG (tag g) = g := by
    have h : Valid (tag g) := by
      unfold Valid tag
      rw [back]
      exact g.property
    unfold readG
    erw [dif_pos h]
    exact gInj (back _)

  have readPR : Primrec fun x => tag (readG x) := by
    refine (Primrec.ite validPR Primrec.id (const (tag 1))).of_eq ?_
    intro x
    unfold readG
    by_cases h : Valid x
    · erw [if_pos h, dif_pos h]; rfl
    · erw [if_neg h, dif_neg h]

  have validTag (g : G) : Valid (tag g) := by
    unfold Valid tag
    rw [back]
    exact g.property

  have validMember (L : List M) (b : M) :
      Member (L, b) ↔ ((∀ a ∈ L, Valid a) ∧ Valid b) ∧ readG b ∈ groupOf L := by
    have hs (h : ∀ a ∈ L, Valid a) : gens L h = asSet L := by
      ext g
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, by unfold readG; erw [dif_pos (h _ ha)]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, by unfold readG; erw [dif_pos (h _ ha)]⟩
    constructor
    · rintro ⟨hl, hb, h⟩
      refine ⟨⟨hl, hb⟩, ?_⟩
      unfold groupOf readG
      erw [← hs hl, dif_pos (show Valid b from hb)]
      exact h
    · rintro ⟨⟨hl, hb⟩, h⟩
      unfold groupOf readG at h
      erw [← hs hl, dif_pos hb] at h
      exact ⟨hl, hb, h⟩

  have normalRE : REPred fun x : X => readG x.2 ∈ groupOf x.1 := by
    have hp : Primrec fun l : List M => l.map (fun a => tag (readG a)) :=
      list_map Primrec.id (g := fun _ x => tag (readG x)) (readPR.comp snd)
    refine (rComp positive ((hp.comp fst).pair (readPR.comp snd))).of_eq ?_
    rintro ⟨L, b⟩
    rw [validMember]
    have hx : ∀ a ∈ L.map (fun x => tag (readG x)), Valid a := by
      intro a ha
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      exact validTag _
    have hL : asSet (L.map (fun x => tag (readG x))) = asSet L := by
      ext g
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        exact ⟨c, hc, (readTag _).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, readTag _⟩
    rw [and_iff_right ⟨hx, validTag _⟩, readTag]
    unfold groupOf
    rw [hL]

  have gt {α : Type} [Primcodable α] {f : α → G} (hf : Primrec fun a => tag (f a)) (i j : Fin 3) :
      Primrec fun a => (f a).val i j :=
    ((entry i j).comp hf).of_eq fun a => by unfold tag; rw [back]

  have gmul {α : Type} [Primcodable α] {f g : α → G}
      (hf : Primrec fun a => tag (f a)) (hg : Primrec fun a => tag (g a)) :
      Primrec fun a => tag (f a * g a) :=
    (prodPR.comp hf hg).of_eq fun a => by simp only [prodM, tag, back, av]

  have ginv {α : Type} [Primcodable α] {f : α → G}
      (hf : Primrec fun a => tag (f a)) : Primrec fun a => tag ((f a)⁻¹) := by
    refine pack (f := fun a => ((f a)⁻¹ : G).val) ?_
    intro i j
    have invval (g : G) : (g⁻¹ : G).val = g.val.adjugate := Matrix.SpecialLinearGroup.coe_inv g
    simp only [invval, Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j
    · exact psub (pmul (gt hf 1 1) (gt hf 2 2)) (pmul (gt hf 1 2) (gt hf 2 1))
    · simp only [neg_add_eq_sub]
      exact psub (pmul (gt hf 0 2) (gt hf 2 1)) (pmul (gt hf 0 1) (gt hf 2 2))
    · exact psub (pmul (gt hf 0 1) (gt hf 1 2)) (pmul (gt hf 0 2) (gt hf 1 1))
    · simp only [neg_add_eq_sub]
      exact psub (pmul (gt hf 1 2) (gt hf 2 0)) (pmul (gt hf 1 0) (gt hf 2 2))
    · exact psub (pmul (gt hf 0 0) (gt hf 2 2)) (pmul (gt hf 0 2) (gt hf 2 0))
    · simp only [neg_add_eq_sub]
      exact psub (pmul (gt hf 0 2) (gt hf 1 0)) (pmul (gt hf 0 0) (gt hf 1 2))
    · exact psub (pmul (gt hf 1 0) (gt hf 2 1)) (pmul (gt hf 1 1) (gt hf 2 0))
    · simp only [neg_add_eq_sub]
      exact psub (pmul (gt hf 0 1) (gt hf 2 0)) (pmul (gt hf 0 0) (gt hf 2 1))
    · exact psub (pmul (gt hf 0 0) (gt hf 1 1)) (pmul (gt hf 0 1) (gt hf 1 0))

  have gmem {α : Type} [Primcodable α] {f : α → G} {L : α → List M}
      (hl : Primrec L) (hf : Primrec fun a => tag (f a)) :
      REPred fun a => f a ∈ groupOf (L a) :=
    (rComp normalRE (hl.pair hf)).of_eq fun a => by rw [readTag]

  let Col (A B : G) (j : Fin 3) : Prop := ∀ i, A.val i j = B.val i j

  let TailEq (A B : G) : Prop := A.val 1 1 = B.val 1 1 ∧ A.val 2 1 = B.val 2 1

  let Miss (K : Subgroup G) (C : G) : Prop :=
    (∃ j : Fin 3, ¬ ∃ k ∈ K, Col k C j) ∨
      ∃ r ∈ K, ∃ D : G, r * D = C ∧ Col D 1 0 ∧
        ¬ ∃ k ∈ K, Col k 1 0 ∧ TailEq k D

  let Covers (S : Set G) (T : Set G) (K : Subgroup G) : Prop :=
    1 ∈ T ∧ ∀ t ∈ T, ∀ a ∈ S,
      (∃ u ∈ T, ∃ k ∈ K, a * t = u * k) ∧ (∃ u ∈ T, ∃ k ∈ K, t = a * (u * k))

  have coverCriterion :
    ∀ {S : Set G}, S.Finite → ∀ B : G,
      B ∉ Subgroup.closure S ↔
        ∃ (T : Set G) (K : Subgroup G), T.Finite ∧ K.FG ∧ Covers S T K ∧
          ∀ t ∈ T, Miss K (t⁻¹ * B) := geometry

  -- Turn the two semidecisions into a test for a missed coset.
  have colIff (A B : G) (j : Fin 3) :
      (A.val 0 j = B.val 0 j ∧ A.val 1 j = B.val 1 j ∧ A.val 2 j = B.val 2 j) ↔ Col A B j := by
    constructor
    · rintro ⟨a, b, c⟩ i
      fin_cases i
      · exact a
      · exact b
      · exact c
    · exact fun h => ⟨h 0, h 1, h 2⟩

  have missRE : REPred fun x : X => Miss (groupOf x.1) (readG x.2) := by
    have col (j : Fin 3) :
        REPred fun x : X => ¬ ∃ k ∈ groupOf x.1, Col k (readG x.2) j := by
      have h : Primrec fun x : X => tag (readG x.2) := readPR.comp snd
      refine (rComp (h1 j) (fst.pair ((gt h 0 j).pair ((gt h 1 j).pair (gt h 2 j))))).of_eq ?_
      intro x
      apply not_congr
      refine exists_congr fun g => and_congr_right fun _ => ?_
      simp only [Prod.mk.injEq]
      exact colIff _ _ _
    have first : REPred fun x : X => ∃ j : Fin 3, ¬ ∃ k ∈ groupOf x.1, Col k (readG x.2) j := by
      refine (rOr (col 0) (rOr (col 1) (col 2))).of_eq ?_
      intro x
      simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
      rfl
    let F := fun x : X × M => (readG x.2)⁻¹ * readG x.1.2
    have hF : Primrec fun x => tag (F x) :=
      gmul (ginv (readPR.comp snd)) (readPR.comp (snd.comp fst))
    have fixed : PrimrecPred fun x => Col (F x) 1 0 := by
      refine ((Primrec.eq.comp (gt hF 0 0) (const 1)).and
        ((Primrec.eq.comp (gt hF 1 0) (const 0)).and
          (Primrec.eq.comp (gt hF 2 0) (const 0)))).of_eq ?_
      intro x
      exact colIff (F x) 1 0
    have blocked : REPred fun x : X × M =>
        ¬ ∃ k ∈ groupOf x.1.1, Col k 1 0 ∧ TailEq k (F x) := by
      refine (rComp h2 ((fst.comp fst).pair ((gt hF 1 1).pair (gt hF 2 1)))).of_eq ?_
      intro x
      simp only [Col, TailEq, Prod.mk.injEq]
      rfl
    have neg : REPred fun x : X =>
        ∃ y : M, readG y ∈ groupOf x.1 ∧ Col (F (x, y)) 1 0 ∧
          ¬ ∃ k ∈ groupOf x.1, Col k 1 0 ∧ TailEq k (F (x, y)) := by
      apply rEx
      exact rAnd (rComp normalRE ((fst.comp fst).pair snd))
        (rAnd fixed.computablePred.to_re blocked)
    refine (rOr first neg).of_eq ?_
    intro x
    unfold Miss
    apply or_congr_right
    constructor
    · rintro ⟨y, hy, hf, hb⟩
      exact ⟨readG y, hy, F (x, y), mul_inv_cancel_left _ _, hf, hb⟩
    · rintro ⟨r, hr, D, hd, hf, hb⟩
      refine ⟨tag r, ?_⟩
      have he : F (x, tag r) = D := by
        unfold F
        rw [readTag, ← hd]
        exact inv_mul_cancel_left r D
      rw [he, readTag]
      exact ⟨hr, hf, hb⟩

  have rEvery {α : Type} [Primcodable α] {L : α → List M} {P : α → G → Prop}
      (hl : Primrec L) (h : REPred fun x : α × M => P x.1 (readG x.2)) :
      REPred fun a => ∀ g ∈ asSet (L a), P a g := by
    refine (rAll (P := fun a m => P a (readG m)) h hl).of_eq ?_
    intro a
    exact ⟨fun h g ⟨m, hm, he⟩ => he ▸ h m hm, fun h m hm => h _ ⟨m, hm, rfl⟩⟩

  have rAny {α : Type} [Primcodable α] {L : α → List M} {P : α → G → Prop}
      (hl : Primrec L) (h : REPred fun x : α × M => P x.1 (readG x.2)) :
      REPred fun a => ∃ g ∈ asSet (L a), P a g := by
    have hm : PrimrecPred fun x : α × M => x.2 ∈ L x.1 := by
      refine (Primrec.eq.exists_mem_list.comp (hl.comp fst) snd).of_eq ?_
      intro x
      exact ⟨fun ⟨m, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩
    refine (rEx (P := fun a m => m ∈ L a ∧ P a (readG m)) (rAnd hm.computablePred.to_re h)).of_eq ?_
    intro a
    constructor
    · rintro ⟨m, h1, h2⟩
      exact ⟨_, ⟨m, h1, rfl⟩, h2⟩
    · rintro ⟨g, ⟨m, h1, rfl⟩, h2⟩
      exact ⟨m, h1, h2⟩

  have rFactor {α : Type} [Primcodable α] {L : α → List M} {l : α → List M} {f : α → G}
      (hl : Primrec L) (hk : Primrec l)
      (hf : Primrec fun x => tag (f x)) :
      REPred fun x => ∃ u ∈ asSet (L x), ∃ k ∈ groupOf (l x), f x = u * k := by
    have h : REPred fun x : α × M => (readG x.2)⁻¹ * f x.1 ∈ groupOf (l x.1) :=
      gmem (hk.comp fst) (gmul (ginv (readPR.comp snd)) (hf.comp fst))
    refine (rAny (P := fun a g => g⁻¹ * f a ∈ groupOf (l a)) hl h).of_eq ?_
    intro x
    refine exists_congr fun u => and_congr_right fun _ => ?_
    exact ⟨fun hu => ⟨_, hu, (mul_inv_cancel_left _ _).symm⟩, fun ⟨k, hk, he⟩ => by
      rw [he, inv_mul_cancel_left]
      exact hk⟩

  have rCovers {α : Type} [Primcodable α] {s t l : α → List M}
      (hs : Primrec s) (ht : Primrec t) (hl : Primrec l) :
      REPred fun x => Covers (asSet (s x)) (asSet (t x)) (groupOf (l x)) := by
    have ho : REPred fun x => (1 : G) ∈ asSet (t x) := by
      have h0 : PrimrecPred fun x : α × M => readG x.2 = 1 := by
        refine (Primrec.eq.comp (readPR.comp snd) (const (tag 1))).of_eq ?_
        intro x
        exact ⟨fun h => by simpa only [readTag] using congrArg readG h, fun h => congrArg tag h⟩
      exact (rAny (P := fun _ g => g = 1) ht h0.computablePred.to_re).of_eq
        fun _ => ⟨fun ⟨u, h, e⟩ => e ▸ h, fun h => ⟨1, h, rfl⟩⟩
    unfold Covers
    refine rAnd ho ?_
    apply rEvery ht
    apply rEvery (hs.comp fst)
    let A := fun x : (α × M) × M => readG x.2
    let T := fun x : (α × M) × M => readG x.1.2
    have ha : Primrec fun x => tag (A x) := readPR.comp snd
    have hu : Primrec fun x => tag (T x) := readPR.comp (snd.comp fst)
    have htl := ht.comp (fst.comp (fst (β := M) (α := α × M)))
    have hll := hl.comp (fst.comp (fst (β := M) (α := α × M)))
    refine rAnd (rFactor htl hll (gmul ha hu)) ?_
    refine (rFactor htl hll (gmul (ginv ha) hu)).of_eq ?_
    intro x
    refine exists_congr fun u => and_congr_right fun _ =>
      exists_congr fun k => and_congr_right fun _ => ?_
    exact inv_mul_eq_iff_eq_mul

  -- Enumerate all candidate covers. Each transition needs only a positive word.
  have repList {T : Set G} (ht : T.Finite) : ∃ L : List M, asSet L = T := by
    classical
    obtain ⟨s, rfl⟩ := ht.exists_finset_coe
    refine ⟨s.toList.map tag, ?_⟩
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [readTag]
      exact Finset.mem_toList.mp hb
    · intro hg
      exact ⟨tag g, List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hg, rfl⟩, readTag _⟩

  have asFinite (L : List M) : (asSet L).Finite := L.finite_toSet.image _

  have negative :
      REPred fun x : X => readG x.2 ∉ groupOf x.1 := by
    have h : REPred fun x : X => ∃ p : List M × List M,
        Covers (asSet x.1) (asSet p.1) (groupOf p.2) ∧
          ∀ t ∈ asSet p.1, Miss (groupOf p.2) (t⁻¹ * readG x.2) := by
      apply rEx
      refine rAnd (rCovers (fst.comp fst) (fst.comp snd) (snd.comp snd)) ?_
      apply rEvery (fst.comp snd)
      refine (rComp missRE ((snd.comp (snd.comp fst)).pair
        (gmul (ginv (readPR.comp snd)) (readPR.comp (snd.comp (fst.comp fst)))))).of_eq ?_
      intro a
      rw [readTag]
    refine h.of_eq ?_
    intro x
    unfold groupOf
    rw [coverCriterion (asFinite x.1)]
    constructor
    · rintro ⟨⟨t, l⟩, hc, hm⟩
      exact ⟨asSet t, groupOf l, asFinite t, (groupOf l).fg_iff.mpr ⟨_, rfl, asFinite l⟩, hc, hm⟩
    · rintro ⟨T, K, ht, hk, hc, hm⟩
      obtain ⟨s, hs, hfs⟩ := K.fg_iff.mp hk
      obtain ⟨t, rfl⟩ := repList ht
      obtain ⟨l, rfl⟩ := repList hfs
      subst K
      exact ⟨(t, l), hc, hm⟩

  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨positive, ?_⟩
  have invalid : PrimrecPred fun x : X => ¬ ((∀ a ∈ x.1, Valid a) ∧ Valid x.2) :=
    ((validPR.forall_mem_list.comp fst).and (validPR.comp snd)).not
  refine (rOr invalid.computablePred.to_re negative).of_eq ?_
  rintro ⟨L, b⟩
  rw [validMember]
  exact not_and_or.symm

theorem main : H1 → H2 → type_of% @OMA.S_subgroup_membership_sl3z.main := by
  exact algorithm

end OMA.R_subgroup_membership_sl3z_R1
