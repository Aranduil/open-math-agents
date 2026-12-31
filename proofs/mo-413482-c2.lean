import OMAStatements.S_mo_413482_c2

/-!
Proof outline. Write Gam for the image of Sp(4, Z) in GL(4, Q) and cj g K for g K g⁻¹.

1. General groups: Good Gam g says that conjugation by g keeps the index in Gam of every
   finite-index subgroup of Gam whose conjugate stays in Gam. It holds for g in Gam, is closed
   under products (given a finite-index subgroup that the right factor conjugates into Gam), and
   holds for t when an injective endomorphism fixes Gam and sends t to its inverse.
2. Symplectic similitudes (gᵀ J g = c J) conjugate a principal congruence subgroup into Gam.
3. Transpose-inverse fixes Gam and inverts symmetric matrices, so diagonal elements are Good.
4. If a finite-index K has g K g⁻¹ inside Gam, then g is a similitude: powers of five integral
   unipotents lie in K, and the form gᵀ J g is then forced to be a multiple of J.
5. Row operations from Sp(4, Z) (two embedded SL(2, Z) and the block diagonal one) bring a
   similitude to triangular form in the order 1, 2, 4, 3.
6. A triangular similitude is a diagonal one times a unipotent one, and the unipotent one is
   conjugate by diag(q³, q², 1, q) to an element of Gam.
7. The statement follows, using g⁻¹ for the case where only the second index is finite.
-/
namespace OMA.P_mo_413482_c2

open OMA.S_mo_413482_c2

section abstract

variable {G : Type*} [Group G]

/-- The conjugate subgroup `g K g⁻¹`. -/
def cj (g : G) (K : Subgroup G) : Subgroup G := K.map (MulAut.conj g).toMonoidHom

theorem mem_cj {g : G} {K : Subgroup G} {x : G} : x ∈ cj g K ↔ ∃ k ∈ K, g * k * g⁻¹ = x := by
  unfold cj
  rw [Subgroup.mem_map]
  rfl

theorem cj_inj (g : G) : Function.Injective (MulAut.conj g).toMonoidHom :=
  (MulAut.conj g).injective

theorem cj_mono (g : G) {K L : Subgroup G} (h : K ≤ L) : cj g K ≤ cj g L :=
  Subgroup.map_mono h

theorem cj_mul (g h : G) (K : Subgroup G) : cj g (cj h K) = cj (g * h) K := by
  ext x
  simp only [mem_cj]
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by group⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨h * k * h⁻¹, ⟨k, hk, rfl⟩, by group⟩

theorem cj_relIndex (g : G) (K L : Subgroup G) : (cj g K).relIndex (cj g L) = K.relIndex L :=
  Subgroup.relIndex_map_map_of_injective K L (cj_inj g)

theorem cj_one (K : Subgroup G) : cj 1 K = K := by
  ext x
  simp only [mem_cj]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · intro hx
    exact ⟨x, hx, by group⟩

theorem cj_inv_cj (g : G) (K : Subgroup G) : cj g⁻¹ (cj g K) = K := by
  rw [cj_mul, inv_mul_cancel, cj_one]

theorem cj_cj_inv (g : G) (K : Subgroup G) : cj g (cj g⁻¹ K) = K := by
  rw [cj_mul, mul_inv_cancel, cj_one]

theorem cj_self {Γ : Subgroup G} {g : G} (hg : g ∈ Γ) : cj g Γ = Γ := by
  ext x
  rw [mem_cj]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact Γ.mul_mem (Γ.mul_mem hg hk) (Γ.inv_mem hg)
  · intro hx
    exact ⟨g⁻¹ * x * g, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hx) hg, by group⟩

/-- Conjugation by `g` preserves the index in `Γ` of every finite-index subgroup of `Γ` whose
conjugate stays in `Γ`. -/
def Good (Γ : Subgroup G) (g : G) : Prop :=
  ∀ K : Subgroup G, K ≤ Γ → cj g K ≤ Γ → K.relIndex Γ ≠ 0 → (cj g K).relIndex Γ = K.relIndex Γ

/-- Some finite-index subgroup of `Γ` is conjugated into `Γ` by `g`. -/
def Comm (Γ : Subgroup G) (g : G) : Prop :=
  ∃ K0 : Subgroup G, K0 ≤ Γ ∧ K0.relIndex Γ ≠ 0 ∧ cj g K0 ≤ Γ

theorem good_of_mem {Γ : Subgroup G} {g : G} (hg : g ∈ Γ) : Good Γ g := by
  intro K _ _ _
  have h := cj_relIndex g K Γ
  rwa [cj_self hg] at h

theorem good_mul {Γ : Subgroup G} {g h : G} (hg : Good Γ g) (hh : Good Γ h) (hc : Comm Γ h) :
    Good Γ (g * h) := by
  intro K hK hKc hKf
  obtain ⟨K0, hK0, hK0f, hK0c⟩ := hc
  have h1 : K ⊓ K0 ≤ K := inf_le_left
  have h2 : K ⊓ K0 ≤ Γ := h1.trans hK
  have h3 : cj h (K ⊓ K0) ≤ Γ := (cj_mono h inf_le_right).trans hK0c
  have ha : (K ⊓ K0).relIndex K ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    intro h0
    exact hK0f (Subgroup.relIndex_eq_zero_of_le_right hK h0)
  have hm : (K ⊓ K0).relIndex K * K.relIndex Γ = (K ⊓ K0).relIndex Γ :=
    Subgroup.relIndex_mul_relIndex (K ⊓ K0) K Γ h1 hK
  have hf : (K ⊓ K0).relIndex Γ ≠ 0 := by
    rw [← hm]
    exact mul_ne_zero ha hKf
  have e1 := hh (K ⊓ K0) h2 h3 hf
  have h4 : cj g (cj h (K ⊓ K0)) ≤ Γ := by
    rw [cj_mul]
    exact (cj_mono _ h1).trans hKc
  have e2 := hg (cj h (K ⊓ K0)) h3 h4 (by rw [e1]; exact hf)
  rw [cj_mul, e1] at e2
  have hm2 := Subgroup.relIndex_mul_relIndex (cj (g * h) (K ⊓ K0)) (cj (g * h) K) Γ
    (cj_mono _ h1) hKc
  rw [cj_relIndex, e2, ← hm] at hm2
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hm2

theorem good_of_flip {Γ : Subgroup G} {t : G} (θ : G →* G) (hθ : Function.Injective θ)
    (hΓ : Γ.map θ = Γ) (ht : θ t = t⁻¹) : Good Γ t := by
  intro K hK hKc _
  have hK0 : K ≤ Γ ⊓ cj t⁻¹ Γ := by
    refine le_inf hK ?_
    have h := cj_mono t⁻¹ hKc
    rwa [cj_inv_cj] at h
  have hc : cj t (Γ ⊓ cj t⁻¹ Γ) = cj t Γ ⊓ Γ := by
    have h := Subgroup.map_inf_eq Γ (cj t⁻¹ Γ) (MulAut.conj t).toMonoidHom (cj_inj t)
    have h' : cj t (Γ ⊓ cj t⁻¹ Γ) = cj t Γ ⊓ cj t (cj t⁻¹ Γ) := h
    rw [h', cj_cj_inv]
  have hθ0 : (cj t Γ).map θ = cj t⁻¹ Γ := by
    ext x
    simp only [Subgroup.mem_map, mem_cj]
    constructor
    · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨θ k, ?_, ?_⟩
      · rw [← hΓ]
        exact Subgroup.mem_map_of_mem θ hk
      · simp [map_mul, ht]
    · rintro ⟨k, hk, rfl⟩
      rw [← hΓ] at hk
      obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hk
      exact ⟨t * k' * t⁻¹, ⟨k', hk', rfl⟩, by simp [map_mul, ht]⟩
  have hθ1 : (cj t Γ ⊓ Γ).map θ = Γ ⊓ cj t⁻¹ Γ := by
    rw [Subgroup.map_inf_eq _ _ _ hθ, hΓ, hθ0, inf_comm]
  have e0 : (cj t (Γ ⊓ cj t⁻¹ Γ)).relIndex Γ = (Γ ⊓ cj t⁻¹ Γ).relIndex Γ := by
    have h := Subgroup.relIndex_map_map_of_injective (cj t Γ ⊓ Γ) Γ hθ
    rw [hθ1, hΓ] at h
    rw [hc]
    exact h.symm
  have m1 := Subgroup.relIndex_mul_relIndex K (Γ ⊓ cj t⁻¹ Γ) Γ hK0 inf_le_left
  have m2 := Subgroup.relIndex_mul_relIndex (cj t K) (cj t (Γ ⊓ cj t⁻¹ Γ)) Γ (cj_mono t hK0)
    (by rw [hc]; exact inf_le_right)
  rw [cj_relIndex, e0, m1] at m2
  exact m2.symm

end abstract

section concrete

open Matrix

abbrev I := Fin 2 ⊕ Fin 2

abbrev Jq : Matrix I I ℚ := Matrix.J (Fin 2) ℚ

abbrev Jz : Matrix I I ℤ := Matrix.J (Fin 2) ℤ

theorem toQ_eq (A : Matrix I I ℤ) : toQ A = A.map (Int.castRingHom ℚ) := rfl

theorem toQ_mul (A B : Matrix I I ℤ) : toQ (A * B) = toQ A * toQ B := by
  rw [toQ_eq, toQ_eq, toQ_eq, Matrix.map_mul]

theorem toQ_one : toQ (1 : Matrix I I ℤ) = 1 := by
  rw [toQ_eq, Matrix.map_one] <;> simp

theorem toQ_add (A B : Matrix I I ℤ) : toQ (A + B) = toQ A + toQ B := by
  rw [toQ_eq, toQ_eq, toQ_eq, Matrix.map_add]
  intro a b
  simp

theorem toQ_transpose (A : Matrix I I ℤ) : toQ Aᵀ = (toQ A)ᵀ := by
  rw [toQ_eq, toQ_eq, Matrix.transpose_map]

theorem toQ_J : toQ Jz = Jq := by
  rw [toQ_eq]
  exact Matrix.map_J (l := Fin 2) (R := ℤ) (Int.castRingHom ℚ)

theorem toQ_inj : Function.Injective toQ :=
  Matrix.map_injective Int.cast_injective

theorem toQ_smul (n : ℕ) (A : Matrix I I ℤ) : toQ ((n : ℤ) • A) = (n : ℚ) • toQ A := by
  ext i j
  simp only [toQ, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rfl

def φ : Sp4 →* Matrix I I ℚ :=
  (RingHom.mapMatrix (Int.castRingHom ℚ)).toMonoidHom.comp
    (Matrix.symplecticGroup (Fin 2) ℤ).subtype

def ψ : Sp4 →* GL I ℚ := φ.toHomUnits

theorem ψ_val (A : Sp4) : ((ψ A : GL I ℚ) : Matrix I I ℚ) = toQ (A : Matrix I I ℤ) := rfl

theorem ψ_inj : Function.Injective ψ := by
  intro A B h
  apply Subtype.ext
  apply toQ_inj
  rw [← ψ_val, ← ψ_val, h]

/-- `Sp(4, ℤ)` inside `GL(4, ℚ)`. -/
def Gam : Subgroup (GL I ℚ) := ψ.range

theorem mem_Gam {x : GL I ℚ} : x ∈ Gam ↔
    (∃ Z : Matrix I I ℤ, toQ Z = (x : Matrix I I ℚ)) ∧
      (x : Matrix I I ℚ)ᵀ * Jq * (x : Matrix I I ℚ) = Jq := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨⟨A, (ψ_val A).symm⟩, ?_⟩
    rw [ψ_val, ← toQ_transpose, ← toQ_J, ← toQ_mul, ← toQ_mul]
    congr 1
    exact SymplecticGroup.mem_iff'.1 A.2
  · rintro ⟨⟨Z, hZ⟩, hs⟩
    have hZs : Zᵀ * Jz * Z = Jz := by
      apply toQ_inj
      rw [toQ_mul, toQ_mul, toQ_transpose, toQ_J, hZ]
      exact hs
    refine ⟨⟨Z, SymplecticGroup.mem_iff'.2 hZs⟩, ?_⟩
    apply Units.ext
    rw [ψ_val]
    exact hZ

/-- `g` is a symplectic similitude with multiplier `c`. -/
def Sim (g : GL I ℚ) (c : ℚ) : Prop :=
  (g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ) = c • Jq

theorem sim_mul {g h : GL I ℚ} {c d : ℚ} (hg : Sim g c) (hh : Sim h d) : Sim (g * h) (c * d) := by
  unfold Sim at *
  rw [Units.val_mul, Matrix.transpose_mul]
  calc (h : Matrix I I ℚ)ᵀ * (g : Matrix I I ℚ)ᵀ * Jq * ((g : Matrix I I ℚ) * (h : Matrix I I ℚ))
      = (h : Matrix I I ℚ)ᵀ * ((g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ)) *
          (h : Matrix I I ℚ) := by simp only [Matrix.mul_assoc]
    _ = c • ((h : Matrix I I ℚ)ᵀ * Jq * (h : Matrix I I ℚ)) := by
        rw [hg, Matrix.mul_smul, Matrix.smul_mul]
    _ = (c * d) • Jq := by rw [hh, smul_smul]

theorem sim_inv {g : GL I ℚ} {c : ℚ} (hg : Sim g c) (hc : c ≠ 0) : Sim g⁻¹ c⁻¹ := by
  unfold Sim at *
  have h1 : (g : Matrix I I ℚ) * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : Jq = c⁻¹ • ((g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ)) := by
    rw [hg, smul_smul, inv_mul_cancel₀ hc, one_smul]
  calc ((g⁻¹ : GL I ℚ) : Matrix I I ℚ)ᵀ * Jq * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ)
      = c⁻¹ • (((g : Matrix I I ℚ) * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ))ᵀ * Jq *
          ((g : Matrix I I ℚ) * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ))) := by
        conv_lhs => rw [h2]
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
    _ = c⁻¹ • Jq := by rw [h1]; simp

theorem sim_of_mem {x : GL I ℚ} (hx : x ∈ Gam) : Sim x 1 := by
  unfold Sim
  rw [one_smul]
  exact (mem_Gam.1 hx).2

theorem sim_ne_zero {g : GL I ℚ} {c : ℚ} (hg : Sim g c) : c ≠ 0 := by
  rintro rfl
  unfold Sim at hg
  rw [zero_smul] at hg
  have h1 : (g : Matrix I I ℚ) * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h3 : Jq = ((g : Matrix I I ℚ) * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ))ᵀ * Jq *
      ((g : Matrix I I ℚ) * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ)) := by rw [h1]; simp
  have h4 : Jq = 0 := by
    rw [h3, Matrix.transpose_mul]
    calc ((g⁻¹ : GL I ℚ) : Matrix I I ℚ)ᵀ * (g : Matrix I I ℚ)ᵀ * Jq *
          ((g : Matrix I I ℚ) * ((g⁻¹ : GL I ℚ) : Matrix I I ℚ))
        = ((g⁻¹ : GL I ℚ) : Matrix I I ℚ)ᵀ * ((g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ)) *
            ((g⁻¹ : GL I ℚ) : Matrix I I ℚ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hg]; simp
  have h5 := congrFun (congrFun h4 (Sum.inr 0)) (Sum.inl 0)
  simp [Matrix.J] at h5

theorem exists_den (M : Matrix I I ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ Z : Matrix I I ℤ, (d : ℚ) • M = toQ Z := by
  refine ⟨∏ i, ∏ j, (M i j).den, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).den_pos
  · have key : ∀ i j, ∃ z : ℤ, ((∏ i, ∏ j, (M i j).den : ℕ) : ℚ) * M i j = z := by
      intro i j
      have h1 : (M i j).den ∣ ∏ i, ∏ j, (M i j).den :=
        (Finset.dvd_prod_of_mem (fun j => (M i j).den) (Finset.mem_univ j)).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ j, (M i j).den) (Finset.mem_univ i))
      obtain ⟨e, he⟩ := h1
      refine ⟨e * (M i j).num, ?_⟩
      rw [he]
      have h2 := Rat.mul_den_eq_num (M i j)
      push_cast
      rw [← h2]
      ring
    choose Z hZ using key
    refine ⟨Matrix.of Z, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, toQ, Matrix.map_apply, Matrix.of_apply]
    exact hZ i j

/-- Reduction mod `N`. -/
def red (N : ℕ) : Sp4 →* (Matrix I I (ZMod N))ˣ :=
  ((RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp
    (Matrix.symplecticGroup (Fin 2) ℤ).subtype).toHomUnits

theorem red_ker_index (N : ℕ) (hN : 0 < N) : (red N).ker.index ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  exact Subgroup.FiniteIndex.index_ne_zero

theorem red_ker_form (N : ℕ) (k : Sp4) (hk : k ∈ (red N).ker) :
    ∃ Y : Matrix I I ℤ, (k : Matrix I I ℤ) = 1 + (N : ℤ) • Y := by
  have h1 : red N k = 1 := hk
  have h2 : ((k : Matrix I I ℤ)).map (Int.castRingHom (ZMod N)) = 1 := congrArg Units.val h1
  have key : ∀ i j, ∃ y : ℤ, (k : Matrix I I ℤ) i j = (1 : Matrix I I ℤ) i j + (N : ℤ) * y := by
    intro i j
    have h3 := congrFun (congrFun h2 i) j
    have h4 : (((k : Matrix I I ℤ) i j : ℤ) : ZMod N) = (((1 : Matrix I I ℤ) i j : ℤ) : ZMod N) := by
      rw [Matrix.map_apply] at h3
      rw [show (((k : Matrix I I ℤ) i j : ℤ) : ZMod N) = (Int.castRingHom (ZMod N)) ((k : Matrix I I ℤ) i j) from rfl, h3]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 h4.symm
    obtain ⟨y, hy⟩ := h5
    exact ⟨y, by linarith⟩
  choose Y hY using key
  refine ⟨Matrix.of Y, ?_⟩
  ext i j
  rw [hY i j]
  simp

theorem comm_of_sim {h : GL I ℚ} {c : ℚ} (hh : Sim h c) : Comm Gam h := by
  have hc := sim_ne_zero hh
  obtain ⟨d1, hd1, H1, hH1⟩ := exists_den (h : Matrix I I ℚ)
  obtain ⟨d2, hd2, H2, hH2⟩ := exists_den ((h⁻¹ : GL I ℚ) : Matrix I I ℚ)
  refine ⟨(red (d1 * d2)).ker.map ψ, Subgroup.map_le_range _ _, ?_, ?_⟩
  · have e : Gam = (⊤ : Subgroup Sp4).map ψ := (MonoidHom.range_eq_map ψ)
    rw [e, Subgroup.relIndex_map_map_of_injective _ _ ψ_inj, Subgroup.relIndex_top_right]
    exact red_ker_index _ (Nat.mul_pos hd1 hd2)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_cj.1 hx
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hy
    obtain ⟨Y, hY⟩ := red_ker_form _ k hk
    rw [mem_Gam]
    constructor
    · refine ⟨1 + H1 * Y * H2, ?_⟩
      rw [Units.val_mul, Units.val_mul, ψ_val, hY, toQ_add, toQ_add, toQ_one, toQ_mul, toQ_mul,
        ← hH1, ← hH2, toQ_smul]
      have h1 : (h : Matrix I I ℚ) * ((h⁻¹ : GL I ℚ) : Matrix I I ℚ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1]
      congr 1
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1
      push_cast
      ring
    · have hs := sim_mul (sim_mul hh (sim_of_mem (Subgroup.mem_map_of_mem ψ (Subgroup.mem_top k) |>
        fun hm => (by rw [← MonoidHom.range_eq_map] at hm; exact hm : ψ k ∈ Gam)))) (sim_inv hh hc)
      unfold Sim at hs
      rw [mul_one, mul_inv_cancel₀ hc, one_smul] at hs
      exact hs

end concrete

section flip

open Matrix

/-- Transpose-inverse on `GL(4, ℚ)`. -/
def θ : GL I ℚ →* GL I ℚ where
  toFun x := ⟨((x⁻¹ : GL I ℚ) : Matrix I I ℚ)ᵀ, (x : Matrix I I ℚ)ᵀ, by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one], by
      rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]⟩
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    simp [Matrix.transpose_mul]

theorem θ_val (x : GL I ℚ) : ((θ x : GL I ℚ) : Matrix I I ℚ) = ((x⁻¹ : GL I ℚ) : Matrix I I ℚ)ᵀ :=
  rfl

theorem θ_inv_val (x : GL I ℚ) :
    (((θ x)⁻¹ : GL I ℚ) : Matrix I I ℚ) = (x : Matrix I I ℚ)ᵀ := rfl

theorem θ_θ (x : GL I ℚ) : θ (θ x) = x := by
  apply Units.ext
  rw [θ_val, θ_inv_val, Matrix.transpose_transpose]

theorem θ_inj : Function.Injective θ := fun x y h => by
  rw [← θ_θ x, ← θ_θ y, h]

theorem θ_mem {x : GL I ℚ} (hx : x ∈ Gam) : θ x ∈ Gam := by
  obtain ⟨B, rfl⟩ := hx
  refine ⟨⟨((B⁻¹ : Sp4) : Matrix I I ℤ)ᵀ, SymplecticGroup.transpose_mem (B⁻¹).2⟩, ?_⟩
  apply Units.ext
  rw [θ_val, ψ_val, ← map_inv, ψ_val, toQ_transpose]

theorem θ_Gam : Gam.map θ = Gam := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact θ_mem hy
  · intro hx
    exact ⟨θ x, θ_mem hx, θ_θ x⟩

theorem good_symm {t : GL I ℚ} (ht : (t : Matrix I I ℚ)ᵀ = (t : Matrix I I ℚ)) : Good Gam t := by
  apply good_of_flip θ θ_inj θ_Gam
  apply Units.ext
  rw [θ_val, Matrix.coe_units_inv, Matrix.transpose_nonsing_inv, ht]

end flip

section similitude

open Matrix

theorem expand_form (M W : Matrix I I ℚ) (a : ℚ) :
    (1 + a • W)ᵀ * M * (1 + a • W) =
      M + a • (Wᵀ * M) + a • (M * W) + (a * a) • (Wᵀ * M * W) := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul]
  abel

theorem nil_pow (W : Matrix I I ℚ) (hW : W * W = 0) (n : ℕ) : (1 + W) ^ n = 1 + (n : ℚ) • W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hW, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel

theorem form_inv {K : Subgroup (GL I ℚ)} {g : GL I ℚ} (hg : cj g K ≤ Gam) {k : GL I ℚ}
    (hk : k ∈ K) :
    (k : Matrix I I ℚ)ᵀ * ((g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ)) * (k : Matrix I I ℚ) =
      (g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ) := by
  have h1 : g * k * g⁻¹ ∈ Gam := hg (mem_cj.2 ⟨k, hk, rfl⟩)
  have h2 := (mem_Gam.1 h1).2
  have h3 : ((g * k * g⁻¹ : GL I ℚ) : Matrix I I ℚ) * (g : Matrix I I ℚ) =
      (g : Matrix I I ℚ) * (k : Matrix I I ℚ) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  calc (k : Matrix I I ℚ)ᵀ * ((g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ)) * (k : Matrix I I ℚ)
      = ((g : Matrix I I ℚ) * (k : Matrix I I ℚ))ᵀ * Jq *
          ((g : Matrix I I ℚ) * (k : Matrix I I ℚ)) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (g : Matrix I I ℚ)ᵀ * (((g * k * g⁻¹ : GL I ℚ) : Matrix I I ℚ)ᵀ * Jq *
          ((g * k * g⁻¹ : GL I ℚ) : Matrix I I ℚ)) * (g : Matrix I I ℚ) := by
        rw [← h3, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2]

theorem step_one {K : Subgroup (GL I ℚ)} (hf : K.relIndex Gam ≠ 0) {g : GL I ℚ}
    (hg : cj g K ≤ Gam) (X : Matrix I I ℤ) (hX : X * X = 0)
    (hmem : 1 + X ∈ Matrix.symplecticGroup (Fin 2) ℤ) :
    (toQ X)ᵀ * ((g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ)) +
      ((g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ)) * toQ X = 0 := by
  set M := (g : Matrix I I ℚ)ᵀ * Jq * (g : Matrix I I ℚ) with hM
  have hxm : ψ ⟨1 + X, hmem⟩ ∈ Gam := ⟨_, rfl⟩
  have hW : toQ X * toQ X = 0 := by
    rw [← toQ_mul, hX]
    ext i j
    simp [toQ]
  have hval : ∀ m : ℕ, (((ψ ⟨1 + X, hmem⟩) ^ m : GL I ℚ) : Matrix I I ℚ) = 1 + (m : ℚ) • toQ X := by
    intro m
    rw [Units.val_pow_eq_pow_val, ψ_val]
    show (toQ (1 + X)) ^ m = _
    rw [toQ_add, toQ_one, nil_pow _ hW]
  obtain ⟨n, hn0, -, hn⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hf hxm
  have hn1 : (ψ ⟨1 + X, hmem⟩) ^ n ∈ K := hn.1
  have hn2 : (ψ ⟨1 + X, hmem⟩) ^ (2 * n) ∈ K := by
    rw [mul_comm, pow_mul]
    exact K.pow_mem hn1 2
  have e1 := form_inv hg hn1
  have e2 := form_inv hg hn2
  rw [hval, expand_form] at e1 e2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  ext i j
  have f1 := congrFun (congrFun e1 i) j
  have f2 := congrFun (congrFun e2 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at f1 f2 ⊢
  push_cast at f2
  have hQ : ((n : ℚ) * n) * ((toQ X)ᵀ * M * toQ X) i j = 0 := by linarith
  have hQ' : ((toQ X)ᵀ * M * toQ X) i j = 0 := by
    rcases mul_eq_zero.1 hQ with h | h
    · exact absurd h (mul_ne_zero hnq hnq)
    · exact h
  rw [hQ'] at f1
  have hP : (n : ℚ) * (((toQ X)ᵀ * M) i j + (M * toQ X) i j) = 0 := by linarith
  rcases mul_eq_zero.1 hP with h | h
  · exact absurd h hnq
  · exact h

end similitude

section forms

open Matrix

def X13 : Matrix I I ℤ := fromBlocks 0 !![1, 0; 0, 0] 0 0
def X31 : Matrix I I ℤ := fromBlocks 0 0 !![1, 0; 0, 0] 0
def X24 : Matrix I I ℤ := fromBlocks 0 !![0, 0; 0, 1] 0 0
def X42 : Matrix I I ℤ := fromBlocks 0 0 !![0, 0; 0, 1] 0
def Xm : Matrix I I ℤ := fromBlocks !![0, 1; 0, 0] 0 0 !![0, 0; -1, 0]


theorem X13_sq : X13 * X13 = 0 := by
  unfold X13
  rw [fromBlocks_multiply, ← fromBlocks_zero]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

theorem X13_mem : 1 + X13 ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold X13
  rw [← fromBlocks_one, fromBlocks_add, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply])


theorem X31_sq : X31 * X31 = 0 := by
  unfold X31
  rw [fromBlocks_multiply, ← fromBlocks_zero]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

theorem X31_mem : 1 + X31 ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold X31
  rw [← fromBlocks_one, fromBlocks_add, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply])


theorem X24_sq : X24 * X24 = 0 := by
  unfold X24
  rw [fromBlocks_multiply, ← fromBlocks_zero]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

theorem X24_mem : 1 + X24 ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold X24
  rw [← fromBlocks_one, fromBlocks_add, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply])


theorem X42_sq : X42 * X42 = 0 := by
  unfold X42
  rw [fromBlocks_multiply, ← fromBlocks_zero]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

theorem X42_mem : 1 + X42 ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold X42
  rw [← fromBlocks_one, fromBlocks_add, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply])


theorem Xm_sq : Xm * Xm = 0 := by
  unfold Xm
  rw [fromBlocks_multiply, ← fromBlocks_zero]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

theorem Xm_mem : 1 + Xm ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold Xm
  rw [← fromBlocks_one, fromBlocks_add, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply])


theorem form_eq (M : Matrix I I ℚ)
    (h13 : (toQ X13)ᵀ * M + M * toQ X13 = 0) (h31 : (toQ X31)ᵀ * M + M * toQ X31 = 0)
    (h24 : (toQ X24)ᵀ * M + M * toQ X24 = 0) (h42 : (toQ X42)ᵀ * M + M * toQ X42 = 0)
    (hm : (toQ Xm)ᵀ * M + M * toQ Xm = 0) : M = (M (Sum.inr 0) (Sum.inl 0)) • Jq := by
  have e_X13_11 := congrFun (congrFun h13 (Sum.inl 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_11
  have e_X13_12 := congrFun (congrFun h13 (Sum.inl 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_12
  have e_X13_13 := congrFun (congrFun h13 (Sum.inl 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_13
  have e_X13_14 := congrFun (congrFun h13 (Sum.inl 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_14
  have e_X13_21 := congrFun (congrFun h13 (Sum.inl 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_21
  have e_X13_22 := congrFun (congrFun h13 (Sum.inl 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_22
  have e_X13_23 := congrFun (congrFun h13 (Sum.inl 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_23
  have e_X13_24 := congrFun (congrFun h13 (Sum.inl 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_24
  have e_X13_31 := congrFun (congrFun h13 (Sum.inr 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_31
  have e_X13_32 := congrFun (congrFun h13 (Sum.inr 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_32
  have e_X13_33 := congrFun (congrFun h13 (Sum.inr 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_33
  have e_X13_34 := congrFun (congrFun h13 (Sum.inr 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_34
  have e_X13_41 := congrFun (congrFun h13 (Sum.inr 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_41
  have e_X13_42 := congrFun (congrFun h13 (Sum.inr 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_42
  have e_X13_43 := congrFun (congrFun h13 (Sum.inr 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_43
  have e_X13_44 := congrFun (congrFun h13 (Sum.inr 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X13] at e_X13_44
  have e_X31_11 := congrFun (congrFun h31 (Sum.inl 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_11
  have e_X31_12 := congrFun (congrFun h31 (Sum.inl 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_12
  have e_X31_13 := congrFun (congrFun h31 (Sum.inl 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_13
  have e_X31_14 := congrFun (congrFun h31 (Sum.inl 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_14
  have e_X31_21 := congrFun (congrFun h31 (Sum.inl 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_21
  have e_X31_22 := congrFun (congrFun h31 (Sum.inl 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_22
  have e_X31_23 := congrFun (congrFun h31 (Sum.inl 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_23
  have e_X31_24 := congrFun (congrFun h31 (Sum.inl 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_24
  have e_X31_31 := congrFun (congrFun h31 (Sum.inr 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_31
  have e_X31_32 := congrFun (congrFun h31 (Sum.inr 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_32
  have e_X31_33 := congrFun (congrFun h31 (Sum.inr 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_33
  have e_X31_34 := congrFun (congrFun h31 (Sum.inr 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_34
  have e_X31_41 := congrFun (congrFun h31 (Sum.inr 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_41
  have e_X31_42 := congrFun (congrFun h31 (Sum.inr 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_42
  have e_X31_43 := congrFun (congrFun h31 (Sum.inr 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_43
  have e_X31_44 := congrFun (congrFun h31 (Sum.inr 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X31] at e_X31_44
  have e_X24_11 := congrFun (congrFun h24 (Sum.inl 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_11
  have e_X24_12 := congrFun (congrFun h24 (Sum.inl 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_12
  have e_X24_13 := congrFun (congrFun h24 (Sum.inl 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_13
  have e_X24_14 := congrFun (congrFun h24 (Sum.inl 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_14
  have e_X24_21 := congrFun (congrFun h24 (Sum.inl 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_21
  have e_X24_22 := congrFun (congrFun h24 (Sum.inl 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_22
  have e_X24_23 := congrFun (congrFun h24 (Sum.inl 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_23
  have e_X24_24 := congrFun (congrFun h24 (Sum.inl 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_24
  have e_X24_31 := congrFun (congrFun h24 (Sum.inr 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_31
  have e_X24_32 := congrFun (congrFun h24 (Sum.inr 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_32
  have e_X24_33 := congrFun (congrFun h24 (Sum.inr 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_33
  have e_X24_34 := congrFun (congrFun h24 (Sum.inr 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_34
  have e_X24_41 := congrFun (congrFun h24 (Sum.inr 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_41
  have e_X24_42 := congrFun (congrFun h24 (Sum.inr 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_42
  have e_X24_43 := congrFun (congrFun h24 (Sum.inr 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_43
  have e_X24_44 := congrFun (congrFun h24 (Sum.inr 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X24] at e_X24_44
  have e_X42_11 := congrFun (congrFun h42 (Sum.inl 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_11
  have e_X42_12 := congrFun (congrFun h42 (Sum.inl 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_12
  have e_X42_13 := congrFun (congrFun h42 (Sum.inl 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_13
  have e_X42_14 := congrFun (congrFun h42 (Sum.inl 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_14
  have e_X42_21 := congrFun (congrFun h42 (Sum.inl 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_21
  have e_X42_22 := congrFun (congrFun h42 (Sum.inl 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_22
  have e_X42_23 := congrFun (congrFun h42 (Sum.inl 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_23
  have e_X42_24 := congrFun (congrFun h42 (Sum.inl 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_24
  have e_X42_31 := congrFun (congrFun h42 (Sum.inr 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_31
  have e_X42_32 := congrFun (congrFun h42 (Sum.inr 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_32
  have e_X42_33 := congrFun (congrFun h42 (Sum.inr 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_33
  have e_X42_34 := congrFun (congrFun h42 (Sum.inr 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_34
  have e_X42_41 := congrFun (congrFun h42 (Sum.inr 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_41
  have e_X42_42 := congrFun (congrFun h42 (Sum.inr 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_42
  have e_X42_43 := congrFun (congrFun h42 (Sum.inr 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_43
  have e_X42_44 := congrFun (congrFun h42 (Sum.inr 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, X42] at e_X42_44
  have e_Xm_11 := congrFun (congrFun hm (Sum.inl 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_11
  have e_Xm_12 := congrFun (congrFun hm (Sum.inl 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_12
  have e_Xm_13 := congrFun (congrFun hm (Sum.inl 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_13
  have e_Xm_14 := congrFun (congrFun hm (Sum.inl 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_14
  have e_Xm_21 := congrFun (congrFun hm (Sum.inl 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_21
  have e_Xm_22 := congrFun (congrFun hm (Sum.inl 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_22
  have e_Xm_23 := congrFun (congrFun hm (Sum.inl 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_23
  have e_Xm_24 := congrFun (congrFun hm (Sum.inl 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_24
  have e_Xm_31 := congrFun (congrFun hm (Sum.inr 0)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_31
  have e_Xm_32 := congrFun (congrFun hm (Sum.inr 0)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_32
  have e_Xm_33 := congrFun (congrFun hm (Sum.inr 0)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_33
  have e_Xm_34 := congrFun (congrFun hm (Sum.inr 0)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_34
  have e_Xm_41 := congrFun (congrFun hm (Sum.inr 1)) (Sum.inl 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_41
  have e_Xm_42 := congrFun (congrFun hm (Sum.inr 1)) (Sum.inl 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_42
  have e_Xm_43 := congrFun (congrFun hm (Sum.inr 1)) (Sum.inr 0)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_43
  have e_Xm_44 := congrFun (congrFun hm (Sum.inr 1)) (Sum.inr 1)
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Xm] at e_Xm_44
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.J] <;> linarith

end forms

theorem sim_of_finite {K : Subgroup (GL I ℚ)} (hf : K.relIndex Gam ≠ 0) {g : GL I ℚ}
    (hg : cj g K ≤ Gam) : ∃ c : ℚ, Sim g c :=
  ⟨_, form_eq _ (step_one hf hg X13 X13_sq X13_mem) (step_one hf hg X31 X31_sq X31_mem)
    (step_one hf hg X24 X24_sq X24_mem) (step_one hf hg X42 X42_sq X42_mem)
    (step_one hf hg Xm Xm_sq Xm_mem)⟩

section reduce

open Matrix

abbrev i1 : I := Sum.inl 0
abbrev i2 : I := Sum.inl 1
abbrev i3 : I := Sum.inr 0
abbrev i4 : I := Sum.inr 1

theorem form_entry (G : Matrix I I ℚ) (a b : I) :
    (Gᵀ * Jq * G) a b =
      G i3 a * G i1 b - G i1 a * G i3 b + G i4 a * G i2 b - G i2 a * G i4 b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J]
  ring

def R13 (p q r t : ℤ) : Matrix I I ℤ :=
  fromBlocks !![p, 0; 0, 1] !![q, 0; 0, 0] !![r, 0; 0, 0] !![t, 0; 0, 1]

def R24 (p q r t : ℤ) : Matrix I I ℤ :=
  fromBlocks !![1, 0; 0, p] !![0, 0; 0, q] !![0, 0; 0, r] !![1, 0; 0, t]

def Rm (p q r t : ℤ) : Matrix I I ℤ :=
  fromBlocks !![p, q; r, t] 0 0 !![t, -r; -q, p]


theorem R13_mem {p q r t : ℤ} (h : p * t - q * r = 1) :
    R13 p q r t ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold R13
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply] <;> linarith)

/-- The element of `Gam` given by `R13`. -/
def eR13 {p q r t : ℤ} (h : p * t - q * r = 1) : GL I ℚ := ψ ⟨R13 p q r t, R13_mem h⟩

theorem eR13_mem {p q r t : ℤ} (h : p * t - q * r = 1) : eR13 h ∈ Gam := ⟨_, rfl⟩


theorem eR13_row1 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR13 h * x : GL I ℚ) : Matrix I I ℚ) i1 b = (p : ℚ) * (x : Matrix I I ℚ) i1 b + q * (x : Matrix I I ℚ) i3 b := by
  rw [Units.val_mul]
  show (toQ (R13 p q r t) * (x : Matrix I I ℚ)) i1 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R13]
  try ring


theorem eR13_row2 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR13 h * x : GL I ℚ) : Matrix I I ℚ) i2 b = (x : Matrix I I ℚ) i2 b := by
  rw [Units.val_mul]
  show (toQ (R13 p q r t) * (x : Matrix I I ℚ)) i2 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R13]
  try ring


theorem eR13_row3 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR13 h * x : GL I ℚ) : Matrix I I ℚ) i3 b = (r : ℚ) * (x : Matrix I I ℚ) i1 b + t * (x : Matrix I I ℚ) i3 b := by
  rw [Units.val_mul]
  show (toQ (R13 p q r t) * (x : Matrix I I ℚ)) i3 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R13]
  try ring


theorem eR13_row4 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR13 h * x : GL I ℚ) : Matrix I I ℚ) i4 b = (x : Matrix I I ℚ) i4 b := by
  rw [Units.val_mul]
  show (toQ (R13 p q r t) * (x : Matrix I I ℚ)) i4 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R13]
  try ring


theorem R24_mem {p q r t : ℤ} (h : p * t - q * r = 1) :
    R24 p q r t ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold R24
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply] <;> linarith)

/-- The element of `Gam` given by `R24`. -/
def eR24 {p q r t : ℤ} (h : p * t - q * r = 1) : GL I ℚ := ψ ⟨R24 p q r t, R24_mem h⟩

theorem eR24_mem {p q r t : ℤ} (h : p * t - q * r = 1) : eR24 h ∈ Gam := ⟨_, rfl⟩


theorem eR24_row1 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR24 h * x : GL I ℚ) : Matrix I I ℚ) i1 b = (x : Matrix I I ℚ) i1 b := by
  rw [Units.val_mul]
  show (toQ (R24 p q r t) * (x : Matrix I I ℚ)) i1 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R24]
  try ring


theorem eR24_row2 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR24 h * x : GL I ℚ) : Matrix I I ℚ) i2 b = (p : ℚ) * (x : Matrix I I ℚ) i2 b + q * (x : Matrix I I ℚ) i4 b := by
  rw [Units.val_mul]
  show (toQ (R24 p q r t) * (x : Matrix I I ℚ)) i2 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R24]
  try ring


theorem eR24_row3 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR24 h * x : GL I ℚ) : Matrix I I ℚ) i3 b = (x : Matrix I I ℚ) i3 b := by
  rw [Units.val_mul]
  show (toQ (R24 p q r t) * (x : Matrix I I ℚ)) i3 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R24]
  try ring


theorem eR24_row4 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eR24 h * x : GL I ℚ) : Matrix I I ℚ) i4 b = (r : ℚ) * (x : Matrix I I ℚ) i2 b + t * (x : Matrix I I ℚ) i4 b := by
  rw [Units.val_mul]
  show (toQ (R24 p q r t) * (x : Matrix I I ℚ)) i4 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, R24]
  try ring


theorem Rm_mem {p q r t : ℤ} (h : p * t - q * r = 1) :
    Rm p q r t ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  unfold Rm
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply] <;> linarith)

/-- The element of `Gam` given by `Rm`. -/
def eRm {p q r t : ℤ} (h : p * t - q * r = 1) : GL I ℚ := ψ ⟨Rm p q r t, Rm_mem h⟩

theorem eRm_mem {p q r t : ℤ} (h : p * t - q * r = 1) : eRm h ∈ Gam := ⟨_, rfl⟩


theorem eRm_row1 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eRm h * x : GL I ℚ) : Matrix I I ℚ) i1 b = (p : ℚ) * (x : Matrix I I ℚ) i1 b + q * (x : Matrix I I ℚ) i2 b := by
  rw [Units.val_mul]
  show (toQ (Rm p q r t) * (x : Matrix I I ℚ)) i1 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Rm]
  try ring


theorem eRm_row2 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eRm h * x : GL I ℚ) : Matrix I I ℚ) i2 b = (r : ℚ) * (x : Matrix I I ℚ) i1 b + t * (x : Matrix I I ℚ) i2 b := by
  rw [Units.val_mul]
  show (toQ (Rm p q r t) * (x : Matrix I I ℚ)) i2 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Rm]
  try ring


theorem eRm_row3 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eRm h * x : GL I ℚ) : Matrix I I ℚ) i3 b = (t : ℚ) * (x : Matrix I I ℚ) i3 b - r * (x : Matrix I I ℚ) i4 b := by
  rw [Units.val_mul]
  show (toQ (Rm p q r t) * (x : Matrix I I ℚ)) i3 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Rm]
  try ring


theorem eRm_row4 {p q r t : ℤ} (h : p * t - q * r = 1) (x : GL I ℚ) (b : I) :
    ((eRm h * x : GL I ℚ) : Matrix I I ℚ) i4 b = -(q : ℚ) * (x : Matrix I I ℚ) i3 b + p * (x : Matrix I I ℚ) i4 b := by
  rw [Units.val_mul]
  show (toQ (Rm p q r t) * (x : Matrix I I ℚ)) i4 b = _
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, toQ, Rm]
  try ring


theorem bez (x y : ℚ) : ∃ p q r t : ℤ, p * t - q * r = 1 ∧ (r : ℚ) * x + t * y = 0 := by
  by_cases h0 : x = 0 ∧ y = 0
  · exact ⟨1, 0, 0, 1, by norm_num, by rw [h0.1, h0.2]; simp⟩
  · have hD : ((x.den : ℚ) * (y.den : ℚ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 x.den_nz) (Nat.cast_ne_zero.2 y.den_nz)
    have hX : ((x.num * (y.den : ℤ) : ℤ) : ℚ) = x * ((x.den : ℚ) * (y.den : ℚ)) := by
      push_cast
      rw [← Rat.mul_den_eq_num x]
      ring
    have hY : ((y.num * (x.den : ℤ) : ℤ) : ℚ) = y * ((x.den : ℚ) * (y.den : ℚ)) := by
      push_cast
      rw [← Rat.mul_den_eq_num y]
      ring
    have hd : (Int.gcd (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ)) : ℤ) ≠ 0 := by
      intro h
      have h' := Int.gcd_eq_zero_iff.1 (by exact_mod_cast h)
      apply h0
      constructor
      · have h1 : ((x.num * (y.den : ℤ) : ℤ) : ℚ) = 0 := by rw [h'.1]; simp
        rw [hX] at h1
        exact (mul_eq_zero.1 h1).resolve_right hD
      · have h1 : ((y.num * (x.den : ℤ) : ℤ) : ℚ) = 0 := by rw [h'.2]; simp
        rw [hY] at h1
        exact (mul_eq_zero.1 h1).resolve_right hD
    obtain ⟨X', hX'⟩ := Int.gcd_dvd_left (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
    obtain ⟨Y', hY'⟩ := Int.gcd_dvd_right (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
    have hb := Int.gcd_eq_gcd_ab (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
    set d : ℤ := (Int.gcd (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ)) : ℤ) with hdd
    set a := Int.gcdA (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
    set b := Int.gcdB (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
    refine ⟨a, b, -Y', X', ?_, ?_⟩
    · have h1 : d * (a * X' - b * -Y') = d * 1 := by
        have h2 : d = d * X' * a + d * Y' * b := by
          calc d = x.num * (y.den : ℤ) * a + y.num * (x.den : ℤ) * b := hb
            _ = d * X' * a + d * Y' * b := by rw [← hX', ← hY']
        linear_combination -h2
      exact mul_left_cancel₀ hd h1
    · have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have hXq : (d : ℚ) * X' = x * ((x.den : ℚ) * (y.den : ℚ)) := by
        rw [← hX]
        exact_mod_cast hX'.symm
      have hYq : (d : ℚ) * Y' = y * ((x.den : ℚ) * (y.den : ℚ)) := by
        rw [← hY]
        exact_mod_cast hY'.symm
      have h3 : (d : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) * (((-Y' : ℤ) : ℚ) * x + X' * y) = 0 := by
        push_cast
        have : (d : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) * (-(Y' : ℚ) * x + X' * y) =
            -((d : ℚ) * Y') * (x * ((x.den : ℚ) * (y.den : ℚ))) +
              ((d : ℚ) * X') * (y * ((x.den : ℚ) * (y.den : ℚ))) := by ring
        rw [this, hXq, hYq]
        ring
      exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hdq hD)

end reduce

section triangular

open Matrix

/-- Upper triangular in the order `i1, i2, i4, i3`. -/
def Tri (x : GL I ℚ) : Prop :=
  (x : Matrix I I ℚ) i2 i1 = 0 ∧ (x : Matrix I I ℚ) i3 i1 = 0 ∧ (x : Matrix I I ℚ) i4 i1 = 0 ∧
    (x : Matrix I I ℚ) i3 i2 = 0 ∧ (x : Matrix I I ℚ) i4 i2 = 0 ∧ (x : Matrix I I ℚ) i3 i4 = 0

theorem sim_entry {x : GL I ℚ} {c : ℚ} (hx : Sim x c) (a b : I) :
    (x : Matrix I I ℚ) i3 a * (x : Matrix I I ℚ) i1 b - (x : Matrix I I ℚ) i1 a * (x : Matrix I I ℚ) i3 b +
      (x : Matrix I I ℚ) i4 a * (x : Matrix I I ℚ) i2 b - (x : Matrix I I ℚ) i2 a * (x : Matrix I I ℚ) i4 b =
        (c • Jq) a b := by
  rw [← form_entry]
  exact congrFun (congrFun hx a) b

theorem reduce {g : GL I ℚ} {c : ℚ} (hg : Sim g c) : ∃ γ ∈ Gam, Tri (γ * g) := by
  have hc := sim_ne_zero hg
  obtain ⟨p1, q1, r1, t1, h1, z1⟩ := bez ((g : Matrix I I ℚ) i1 i1) ((g : Matrix I I ℚ) i3 i1)
  have a31 : ((eR13 h1 * g : GL I ℚ) : Matrix I I ℚ) i3 i1 = 0 := by
    rw [eR13_row3]; exact z1
  obtain ⟨p2, q2, r2, t2, h2, z2⟩ := bez (((eR13 h1 * g : GL I ℚ) : Matrix I I ℚ) i2 i1)
    (((eR13 h1 * g : GL I ℚ) : Matrix I I ℚ) i4 i1)
  have b31 : ((eR24 h2 * (eR13 h1 * g) : GL I ℚ) : Matrix I I ℚ) i3 i1 = 0 := by
    rw [eR24_row3]; exact a31
  have b41 : ((eR24 h2 * (eR13 h1 * g) : GL I ℚ) : Matrix I I ℚ) i4 i1 = 0 := by
    rw [eR24_row4]; exact z2
  obtain ⟨p3, q3, r3, t3, h3, z3⟩ := bez (((eR24 h2 * (eR13 h1 * g) : GL I ℚ) : Matrix I I ℚ) i1 i1)
    (((eR24 h2 * (eR13 h1 * g) : GL I ℚ) : Matrix I I ℚ) i2 i1)
  have c21 : ((eRm h3 * (eR24 h2 * (eR13 h1 * g)) : GL I ℚ) : Matrix I I ℚ) i2 i1 = 0 := by
    rw [eRm_row2]; exact z3
  have c31 : ((eRm h3 * (eR24 h2 * (eR13 h1 * g)) : GL I ℚ) : Matrix I I ℚ) i3 i1 = 0 := by
    rw [eRm_row3, b31, b41]; ring
  have c41 : ((eRm h3 * (eR24 h2 * (eR13 h1 * g)) : GL I ℚ) : Matrix I I ℚ) i4 i1 = 0 := by
    rw [eRm_row4, b31, b41]; ring
  have s3 : Sim (eRm h3 * (eR24 h2 * (eR13 h1 * g))) c := by
    have h := sim_mul (sim_of_mem (eRm_mem h3)) (sim_mul (sim_of_mem (eR24_mem h2))
      (sim_mul (sim_of_mem (eR13_mem h1)) hg))
    rw [one_mul, one_mul, one_mul] at h
    exact h
  generalize hyd : eRm h3 * (eR24 h2 * (eR13 h1 * g)) = y at c21 c31 c41 s3
  have e31 := sim_entry s3 i3 i1
  have e12 := sim_entry s3 i1 i2
  have e14 := sim_entry s3 i1 i4
  simp [Matrix.J, c21, c31, c41] at e31 e12 e14
  have ha : (y : Matrix I I ℚ) i1 i1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e31
    exact hc e31.symm
  have c32 : (y : Matrix I I ℚ) i3 i2 = 0 := by
    rcases e12 with h | h
    · exact absurd h ha
    · exact h
  have c34 : (y : Matrix I I ℚ) i3 i4 = 0 := by
    rcases e14 with h | h
    · exact absurd h ha
    · exact h
  obtain ⟨p4, q4, r4, t4, h4, z4⟩ := bez ((y : Matrix I I ℚ) i2 i2) ((y : Matrix I I ℚ) i4 i2)
  refine ⟨eR24 h4 * (eRm h3 * (eR24 h2 * eR13 h1)), ?_, ?_⟩
  · exact Gam.mul_mem (eR24_mem h4) (Gam.mul_mem (eRm_mem h3)
      (Gam.mul_mem (eR24_mem h2) (eR13_mem h1)))
  · have hy : eR24 h4 * (eRm h3 * (eR24 h2 * eR13 h1)) * g = eR24 h4 * y := by
      rw [← hyd]
      group
    rw [hy]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eR24_row2, c21, c41]; ring
    · rw [eR24_row3]; exact c31
    · rw [eR24_row4, c21, c41]; ring
    · rw [eR24_row3]; exact c32
    · rw [eR24_row4]; exact z4
    · rw [eR24_row3]; exact c34

end triangular

section finish

open Matrix

/-- A diagonal element of `GL(4, ℚ)`. -/
def dg (d : I → ℚ) (hd : ∀ i, d i ≠ 0) : GL I ℚ :=
  ⟨Matrix.diagonal d, Matrix.diagonal (fun i => (d i)⁻¹),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       exact mul_inv_cancel₀ (hd i),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       exact inv_mul_cancel₀ (hd i)⟩

theorem dg_val (d : I → ℚ) (hd : ∀ i, d i ≠ 0) :
    ((dg d hd : GL I ℚ) : Matrix I I ℚ) = Matrix.diagonal d := rfl

theorem dg_inv_val (d : I → ℚ) (hd : ∀ i, d i ≠ 0) :
    (((dg d hd)⁻¹ : GL I ℚ) : Matrix I I ℚ) = Matrix.diagonal (fun i => (d i)⁻¹) := rfl

theorem good_dg (d : I → ℚ) (hd : ∀ i, d i ≠ 0) : Good Gam (dg d hd) :=
  good_symm (by rw [dg_val, Matrix.diagonal_transpose])

theorem good_dg_inv (d : I → ℚ) (hd : ∀ i, d i ≠ 0) : Good Gam (dg d hd)⁻¹ :=
  good_symm (by rw [dg_inv_val, Matrix.diagonal_transpose])

theorem sim_dg (d : I → ℚ) (hd : ∀ i, d i ≠ 0) {c : ℚ} (h13 : d i1 * d i3 = c)
    (h24 : d i2 * d i4 = c) : Sim (dg d hd) c := by
  unfold Sim
  rw [dg_val]
  ext a b
  rw [form_entry]
  fin_cases a <;> fin_cases b <;> simp [Matrix.J, Matrix.diagonal_apply] <;> linarith

/-- The diagonal `(q³, q², 1, q)` in the order `i1, i2, i3, i4`. -/
def dq (q : ℚ) : I → ℚ := Sum.elim ![q ^ 3, q ^ 2] ![1, q]

theorem dq_1 (q : ℚ) : dq q i1 = q ^ 3 := rfl
theorem dq_2 (q : ℚ) : dq q i2 = q ^ 2 := rfl
theorem dq_3 (q : ℚ) : dq q i3 = 1 := rfl
theorem dq_4 (q : ℚ) : dq q i4 = q := rfl

theorem dq_ne {q : ℚ} (hq : q ≠ 0) : ∀ i, dq q i ≠ 0 := by
  intro i
  rcases i with i | i <;> fin_cases i
  · exact pow_ne_zero 3 hq
  · exact pow_ne_zero 2 hq
  · exact one_ne_zero
  · exact hq

theorem conj_entry (d : I → ℚ) (hd : ∀ i, d i ≠ 0) (u : GL I ℚ) (i j : I) :
    ((dg d hd * u * (dg d hd)⁻¹ : GL I ℚ) : Matrix I I ℚ) i j =
      d i * (u : Matrix I I ℚ) i j * (d j)⁻¹ := by
  rw [Units.val_mul, Units.val_mul, dg_inv_val, dg_val, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem integral_entry (n : ℕ) (hn : (n : ℚ) ≠ 0) (u : Matrix I I ℚ) (Z : Matrix I I ℤ)
    (hZ : ∀ i j, (n : ℚ) * u i j = Z i j) (h1 : ∀ i, u i i = 1)
    (t21 : u i2 i1 = 0) (t31 : u i3 i1 = 0) (t41 : u i4 i1 = 0) (t32 : u i3 i2 = 0)
    (t42 : u i4 i2 = 0) (t34 : u i3 i4 = 0) :
    ∀ i j, ∃ z : ℤ, dq n i * u i j * (dq n j)⁻¹ = z := by
  have k11 : ∃ z : ℤ, dq n i1 * u i1 i1 * (dq n i1)⁻¹ = z :=
    ⟨1, by rw [h1, mul_one, mul_inv_cancel₀ (dq_ne hn i1)]; simp⟩
  have k12 : ∃ z : ℤ, dq n i1 * u i1 i2 * (dq n i2)⁻¹ = z := by
    refine ⟨(n : ℤ) ^ 0 * Z i1 i2, ?_⟩
    rw [dq_1, dq_2]
    push_cast
    rw [← hZ]
    field_simp
  have k13 : ∃ z : ℤ, dq n i1 * u i1 i3 * (dq n i3)⁻¹ = z := by
    refine ⟨(n : ℤ) ^ 2 * Z i1 i3, ?_⟩
    rw [dq_1, dq_3]
    push_cast
    rw [← hZ]
    field_simp
  have k14 : ∃ z : ℤ, dq n i1 * u i1 i4 * (dq n i4)⁻¹ = z := by
    refine ⟨(n : ℤ) ^ 1 * Z i1 i4, ?_⟩
    rw [dq_1, dq_4]
    push_cast
    rw [← hZ]
    field_simp
  have k21 : ∃ z : ℤ, dq n i2 * u i2 i1 * (dq n i1)⁻¹ = z :=
    ⟨0, by rw [t21]; simp⟩
  have k22 : ∃ z : ℤ, dq n i2 * u i2 i2 * (dq n i2)⁻¹ = z :=
    ⟨1, by rw [h1, mul_one, mul_inv_cancel₀ (dq_ne hn i2)]; simp⟩
  have k23 : ∃ z : ℤ, dq n i2 * u i2 i3 * (dq n i3)⁻¹ = z := by
    refine ⟨(n : ℤ) ^ 1 * Z i2 i3, ?_⟩
    rw [dq_2, dq_3]
    push_cast
    rw [← hZ]
    field_simp
  have k24 : ∃ z : ℤ, dq n i2 * u i2 i4 * (dq n i4)⁻¹ = z := by
    refine ⟨(n : ℤ) ^ 0 * Z i2 i4, ?_⟩
    rw [dq_2, dq_4]
    push_cast
    rw [← hZ]
    field_simp
  have k31 : ∃ z : ℤ, dq n i3 * u i3 i1 * (dq n i1)⁻¹ = z :=
    ⟨0, by rw [t31]; simp⟩
  have k32 : ∃ z : ℤ, dq n i3 * u i3 i2 * (dq n i2)⁻¹ = z :=
    ⟨0, by rw [t32]; simp⟩
  have k33 : ∃ z : ℤ, dq n i3 * u i3 i3 * (dq n i3)⁻¹ = z :=
    ⟨1, by rw [h1, mul_one, mul_inv_cancel₀ (dq_ne hn i3)]; simp⟩
  have k34 : ∃ z : ℤ, dq n i3 * u i3 i4 * (dq n i4)⁻¹ = z :=
    ⟨0, by rw [t34]; simp⟩
  have k41 : ∃ z : ℤ, dq n i4 * u i4 i1 * (dq n i1)⁻¹ = z :=
    ⟨0, by rw [t41]; simp⟩
  have k42 : ∃ z : ℤ, dq n i4 * u i4 i2 * (dq n i2)⁻¹ = z :=
    ⟨0, by rw [t42]; simp⟩
  have k43 : ∃ z : ℤ, dq n i4 * u i4 i3 * (dq n i3)⁻¹ = z := by
    refine ⟨(n : ℤ) ^ 0 * Z i4 i3, ?_⟩
    rw [dq_4, dq_3]
    push_cast
    rw [← hZ]
    field_simp
  have k44 : ∃ z : ℤ, dq n i4 * u i4 i4 * (dq n i4)⁻¹ = z :=
    ⟨1, by rw [h1, mul_one, mul_inv_cancel₀ (dq_ne hn i4)]; simp⟩
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    first | exact k11 | exact k12 | exact k13 | exact k14 | exact k21 | exact k22 | exact k23 | exact k24 | exact k31 | exact k32 | exact k33 | exact k34 | exact k41 | exact k42 | exact k43 | exact k44

theorem good_unip {u : GL I ℚ} (su : Sim u 1) (hT : Tri u)
    (h1 : ∀ i, (u : Matrix I I ℚ) i i = 1) : Good Gam u := by
  obtain ⟨t21, t31, t41, t32, t42, t34⟩ := hT
  obtain ⟨n, hn, Z, hZ⟩ := exists_den (u : Matrix I I ℚ)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hZe : ∀ i j, (n : ℚ) * (u : Matrix I I ℚ) i j = Z i j := by
    intro i j
    have h := congrFun (congrFun hZ i) j
    simpa [toQ] using h
  have st : Sim (dg (dq n) (dq_ne hnq)) ((n : ℚ) ^ 3) :=
    sim_dg _ _ (by rw [dq_1, dq_3, mul_one]) (by rw [dq_2, dq_4]; ring)
  have h3 : ((n : ℚ) ^ 3) ≠ 0 := pow_ne_zero 3 hnq
  have key := integral_entry n hnq (u : Matrix I I ℚ) Z hZe h1 t21 t31 t41 t32 t42 t34
  choose W hW using key
  have hγ : dg (dq n) (dq_ne hnq) * u * (dg (dq n) (dq_ne hnq))⁻¹ ∈ Gam := by
    rw [mem_Gam]
    constructor
    · refine ⟨Matrix.of W, ?_⟩
      ext i j
      rw [conj_entry, hW i j]
      simp [toQ]
    · have h := sim_mul (sim_mul st su) (sim_inv st h3)
      rw [mul_one, mul_inv_cancel₀ h3] at h
      unfold Sim at h
      rw [one_smul] at h
      exact h
  have hgood : Good Gam ((dg (dq n) (dq_ne hnq))⁻¹ *
      (dg (dq n) (dq_ne hnq) * u * (dg (dq n) (dq_ne hnq))⁻¹) * dg (dq n) (dq_ne hnq)) :=
    good_mul (good_mul (good_dg_inv _ _) (good_of_mem hγ) (comm_of_sim (sim_of_mem hγ)))
      (good_dg _ _) (comm_of_sim st)
  have he : (dg (dq n) (dq_ne hnq))⁻¹ *
      (dg (dq n) (dq_ne hnq) * u * (dg (dq n) (dq_ne hnq))⁻¹) * dg (dq n) (dq_ne hnq) = u := by
    group
  rw [he] at hgood
  exact hgood

theorem good_tri {x : GL I ℚ} {c : ℚ} (hx : Sim x c) (hT : Tri x) : Good Gam x := by
  have hc := sim_ne_zero hx
  obtain ⟨t21, t31, t41, t32, t42, t34⟩ := hT
  have e31 := sim_entry hx i3 i1
  have e42 := sim_entry hx i4 i2
  simp [Matrix.J, t21, t31, t41, t32, t42, t34] at e31 e42
  have d1 : (x : Matrix I I ℚ) i1 i1 ≠ 0 := by
    intro h0; rw [h0] at e31; simp at e31; exact hc e31.symm
  have d3 : (x : Matrix I I ℚ) i3 i3 ≠ 0 := by
    intro h0; rw [h0] at e31; simp at e31; exact hc e31.symm
  have d2 : (x : Matrix I I ℚ) i2 i2 ≠ 0 := by
    intro h0; rw [h0] at e42; simp at e42; exact hc e42.symm
  have d4 : (x : Matrix I I ℚ) i4 i4 ≠ 0 := by
    intro h0; rw [h0] at e42; simp at e42; exact hc e42.symm
  have hd : ∀ i, (x : Matrix I I ℚ) i i ≠ 0 := by
    intro i
    rcases i with i | i <;> fin_cases i <;> first | exact d1 | exact d2 | exact d3 | exact d4
  have st : Sim (dg (fun i => (x : Matrix I I ℚ) i i) hd) c :=
    sim_dg _ _ (by linarith) (by linarith)
  have hu : ∀ i j, (((dg (fun i => (x : Matrix I I ℚ) i i) hd)⁻¹ * x : GL I ℚ) : Matrix I I ℚ) i j =
      ((x : Matrix I I ℚ) i i)⁻¹ * (x : Matrix I I ℚ) i j := by
    intro i j
    rw [Units.val_mul, dg_inv_val, Matrix.diagonal_mul]
  have su : Sim ((dg (fun i => (x : Matrix I I ℚ) i i) hd)⁻¹ * x) 1 := by
    have h := sim_mul (sim_inv st hc) hx
    rw [inv_mul_cancel₀ hc] at h
    exact h
  have hgu : Good Gam ((dg (fun i => (x : Matrix I I ℚ) i i) hd)⁻¹ * x) := by
    apply good_unip su
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hu] <;> simp [t21, t31, t41, t32, t42, t34]
    · intro i
      rw [hu, inv_mul_cancel₀ (hd i)]
  have hgood := good_mul (good_dg (fun i => (x : Matrix I I ℚ) i i) hd) hgu (comm_of_sim su)
  rw [mul_inv_cancel_left] at hgood
  exact hgood

theorem good_of_sim {g : GL I ℚ} {c : ℚ} (hg : Sim g c) : Good Gam g := by
  obtain ⟨γ, hγ, hT⟩ := reduce hg
  have hs : Sim (γ * g) c := by
    have h := sim_mul (sim_of_mem hγ) hg
    rw [one_mul] at h
    exact h
  have hgood := good_mul (good_of_mem (Gam.inv_mem hγ)) (good_tri hs hT) (comm_of_sim hs)
  rw [inv_mul_cancel_left] at hgood
  exact hgood

theorem main : ∀ (G₁ G₂ : Subgroup Sp4) (g : GL (Fin 2 ⊕ Fin 2) ℚ),
    (∀ A ∈ G₁, ∃ B ∈ G₂, toQ (B : Matrix _ _ ℤ) =
      (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) * ((g⁻¹ : GL (Fin 2 ⊕ Fin 2) ℚ) : Matrix _ _ ℚ)) →
    (∀ B ∈ G₂, ∃ A ∈ G₁, toQ (B : Matrix _ _ ℤ) =
      (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) * ((g⁻¹ : GL (Fin 2 ⊕ Fin 2) ℚ) : Matrix _ _ ℚ)) →
    G₁.index = G₂.index := by
  intro G₁ G₂ g h1 h2
  have idx : ∀ G : Subgroup Sp4, (G.map ψ).relIndex Gam = G.index := by
    intro G
    have e : Gam = (⊤ : Subgroup Sp4).map ψ := MonoidHom.range_eq_map ψ
    rw [e, Subgroup.relIndex_map_map_of_injective _ _ ψ_inj, Subgroup.relIndex_top_right]
  have hle : ∀ G : Subgroup Sp4, G.map ψ ≤ Gam := fun G => Subgroup.map_le_range _ _
  have hc : cj g (G₁.map ψ) = G₂.map ψ := by
    ext x
    rw [mem_cj, Subgroup.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.1 hk
      obtain ⟨B, hB, hBA⟩ := h1 A hA
      refine ⟨B, hB, Units.ext ?_⟩
      rw [ψ_val, hBA, Units.val_mul, Units.val_mul, ψ_val]
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, hBA⟩ := h2 B hB
      refine ⟨ψ A, Subgroup.mem_map_of_mem ψ hA, Units.ext ?_⟩
      rw [Units.val_mul, Units.val_mul, ψ_val, ψ_val, hBA]
  have hc' : cj g⁻¹ (G₂.map ψ) = G₁.map ψ := by rw [← hc, cj_inv_cj]
  rw [← idx G₁, ← idx G₂]
  by_cases hf : (G₁.map ψ).relIndex Gam = 0
  · by_cases hf2 : (G₂.map ψ).relIndex Gam = 0
    · rw [hf, hf2]
    · exfalso
      have hle1 : cj g⁻¹ (G₂.map ψ) ≤ Gam := by rw [hc']; exact hle G₁
      obtain ⟨c, hs⟩ := sim_of_finite hf2 hle1
      have h := good_of_sim hs (G₂.map ψ) (hle G₂) hle1 hf2
      rw [hc', hf] at h
      exact hf2 h.symm
  · have hle2 : cj g (G₁.map ψ) ≤ Gam := by rw [hc]; exact hle G₂
    obtain ⟨c, hs⟩ := sim_of_finite hf hle2
    have h := good_of_sim hs (G₁.map ψ) (hle G₁) hle2 hf
    rw [hc] at h
    exact h.symm

end finish

end OMA.P_mo_413482_c2

theorem OMA.solution : type_of% @OMA.S_mo_413482_c2.main := OMA.P_mo_413482_c2.main
