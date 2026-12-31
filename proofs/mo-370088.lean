import OMAStatements.S_mo_370088

namespace OMA.Mo370088Counterexample

open OMA.S_mo_370088

universe u

private abbrev K := ULift.{u} ℂ

private instance algClosed : IsAlgClosed K where
  splits p := by
    let d : K ≃+* ℂ := ULift.ringEquiv
    have hs := (IsAlgClosed.splits (p.map d.toRingHom)).map d.symm.toRingHom
    rw [Polynomial.map_map] at hs
    have hd : d.symm.toRingHom.comp d.toRingHom = RingHom.id K := by
      ext x
      rfl
    rwa [hd, Polynomial.map_id] at hs

private abbrev V := Fin 3 → K
private abbrev G := Automorphism K 3

private def q : QuadraticForm K V := QuadraticMap.proj 0 1

private def line : Submodule K V :=
  LinearMap.ker (LinearMap.proj 1) ⊓ LinearMap.ker (LinearMap.proj 2)

private def e (i : Fin 3) : V := Pi.single i 1

private lemma unit_mul (t : Kˣ) : (t : K) * (↑t⁻¹ : K) = 1 :=
  Units.mul_inv t

private def tri (t : Kˣ) (a b : K) : G where
  toFun v := ![(t : K) * v 0, (↑t⁻¹ : K) * v 1, v 2 + a * v 0 + b * v 1]
  invFun v := ![(↑t⁻¹ : K) * v 0, (t : K) * v 1,
    v 2 + (-(a * (↑t⁻¹ : K))) * v 0 + (-(b * (t : K))) * v 1]
  left_inv v := by
    funext i
    fin_cases i <;> simp [← mul_assoc]
    all_goals ring
  right_inv v := by
    funext i
    fin_cases i <;> simp [← mul_assoc]
    all_goals ring
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp <;> ring

private def flip : G where
  toFun v := ![v 1, v 0, -v 2]
  invFun v := ![v 1, v 0, -v 2]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by funext i; fin_cases i <;> simp

private lemma tri_apply (t : Kˣ) (a b : K) (v : V) :
    tri t a b v = ![(t : K) * v 0, (↑t⁻¹ : K) * v 1, v 2 + a * v 0 + b * v 1] :=
  rfl

private lemma flip_apply (v : V) : flip v = ![v 1, v 0, -v 2] := rfl

private lemma det_entries (g : G) :
    LinearMap.det g.toLinearMap =
      Matrix.det (Matrix.of (fun i j : Fin 3 => g (e j) i)) := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun K (Fin 3))]
  congr 1

private def middle : Subgroup G where
  carrier := {g | ∃ t : Kˣ, ∃ a b : K, g = tri t a b}
  one_mem' := by
    refine ⟨1, 0, 0, ?_⟩
    ext v i
    fin_cases i <;> simp [tri_apply]
  mul_mem' := by
    rintro _ _ ⟨t, a, b, rfl⟩ ⟨s, c, d, rfl⟩
    refine ⟨t * s, a * (s : K) + c, b * (↑s⁻¹ : K) + d, ?_⟩
    ext v i
    fin_cases i <;> simp [LinearEquiv.mul_apply, tri_apply, mul_assoc] <;> ring
  inv_mem' := by
    rintro _ ⟨t, a, b, rfl⟩
    exact ⟨t⁻¹, -(a * (↑t⁻¹ : K)), -(b * (t : K)), by
      apply LinearEquiv.ext
      intro v
      funext i
      change (![(↑t⁻¹ : K) * v 0, (t : K) * v 1,
        v 2 + (-(a * (↑t⁻¹ : K))) * v 0 + (-(b * (t : K))) * v 1] : V) i = _
      simp [tri_apply]⟩

private lemma middle_special : (middle : Set G) ⊆ specialOrthogonal q := by
  rintro _ ⟨t, a, b, rfl⟩
  constructor
  · intro v
    change (tri t a b v) 0 * (tri t a b v) 1 = v 0 * v 1
    simp only [tri_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (t : K) * v 0 * ((↑t⁻¹ : K) * v 1) =
          ((t : K) * (↑t⁻¹ : K)) * (v 0 * v 1) := by ring
      _ = _ := by rw [unit_mul, one_mul]
  · rw [det_entries, Matrix.det_fin_three]
    simp [tri_apply, e, Pi.single_apply]

private lemma middle_connected : @IsConnected _ (zariski K 3) (middle : Set G) := by
  let : TopologicalSpace G := zariski K 3
  let liftUnit : ℂˣ ≃* Kˣ :=
    Units.mapEquiv (ULift.ringEquiv : K ≃+* ℂ).symm.toMulEquiv
  let f : ℂˣ × ℂ × ℂ → G := fun p => tri (liftUnit p.1) ⟨p.2.1⟩ ⟨p.2.2⟩
  have hr : Set.range f = (middle : Set G) := by
    ext g
    constructor
    · rintro ⟨⟨t, a, b⟩, rfl⟩
      exact ⟨liftUnit t, ⟨a⟩, ⟨b⟩, rfl⟩
    · rintro ⟨t, a, b, rfl⟩
      refine ⟨⟨liftUnit.symm t, a.down, b.down⟩, ?_⟩
      simp [f]
  rw [← hr]
  apply isConnected_range
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, rfl⟩
  have ht : Continuous (fun x : ℂˣ × ℂ × ℂ => (liftUnit x.1 : K)) :=
    continuous_uliftUp.comp (Units.continuous_val.comp continuous_fst)
  have ht' : Continuous (fun x : ℂˣ × ℂ × ℂ => (liftUnit x.1 : K)⁻¹) := by
    simp only [← Units.val_inv_eq_inv_val, ← map_inv]
    exact continuous_uliftUp.comp (Units.continuous_coe_inv.comp continuous_fst)
  have hc : Continuous (fun x : ℂˣ × ℂ × ℂ =>
      fun ij : Fin 3 × Fin 3 => f x (e ij.2) ij.1) := by
    apply continuous_pi
    rintro ⟨i, j⟩
    fin_cases i <;> simp [f, tri_apply] <;> fun_prop
  exact ((MvPolynomial.continuous_eval p).comp hc).isOpen_preimage _
    isClosed_singleton.isOpen_compl

private lemma e_eq (g h : G) (H : ∀ i, g (e i) = h (e i)) : g = h := by
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun K (Fin 3)).ext
  intro i
  simpa [Pi.basisFun_apply, e] using H i

private lemma stab_middle : stabilizer q line ⊆ (middle : Set G) := by
  intro g hg
  rcases hg with ⟨⟨hq, hd⟩, hg⟩
  change (∀ v : V, g v 0 * g v 1 = v 0 * v 1) at hq
  have he : e 0 ∈ line := by
    change e 0 1 = 0 ∧ e 0 2 = 0
    simp [e]
  have h01 : g (e 0) 1 = 0 := (hg _ he).1
  have h00_11 : g (e 0) 0 * g (e 1) 1 = 1 := by
    have H := hq (e 0 + e 1)
    have H' := hq (e 1)
    have hR : (e 0 + e 1) 0 * (e 0 + e 1) 1 = 1 := by simp [e]
    have hR' : e 1 0 * e 1 1 = 0 := by simp [e]
    rw [hR] at H
    rw [hR'] at H'
    simp only [map_add, Pi.add_apply, h01, zero_add] at H
    linear_combination H - H'
  have h00 : g (e 0) 0 ≠ 0 := by
    intro h
    simp [h] at h00_11
  have h11 : g (e 1) 1 ≠ 0 := by
    intro h
    simp [h] at h00_11
  have h10 : g (e 1) 0 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right h11
    simpa [e, Pi.single_apply] using hq (e 1)
  have h21 : g (e 2) 1 = 0 := by
    have H := hq (e 0 + e 2)
    have H' := hq (e 2)
    have hR : (e 0 + e 2) 0 * (e 0 + e 2) 1 = 0 := by simp [e]
    have hR' : e 2 0 * e 2 1 = 0 := by simp [e]
    rw [hR] at H
    rw [hR'] at H'
    simp only [map_add, Pi.add_apply, h01, zero_add] at H
    exact (mul_eq_zero.mp (show g (e 0) 0 * g (e 2) 1 = 0 by linear_combination H - H')).resolve_left h00
  have h20 : g (e 2) 0 = 0 := by
    have H := hq (e 1 + e 2)
    have hR : (e 1 + e 2) 0 * (e 1 + e 2) 1 = 0 := by simp [e]
    rw [hR] at H
    simp only [map_add, Pi.add_apply, h10, h21, zero_add, add_zero] at H
    exact (mul_eq_zero.mp H).resolve_right h11
  have h22 : g (e 2) 2 = 1 := by
    rw [det_entries, Matrix.det_fin_three] at hd
    simpa [h01, h10, h21, h20, h00_11] using hd
  let t := Units.mk0 (g (e 0) 0) h00
  have ht : (↑t⁻¹ : K) = g (e 1) 1 := by
    apply mul_left_cancel₀ h00
    exact (unit_mul t).trans h00_11.symm
  refine ⟨t, g (e 0) 2, g (e 1) 2, e_eq _ _ ?_⟩
  intro j
  funext i
  have ht0 : (t : K) = g (e 0) 0 := rfl
  fin_cases j <;> fin_cases i <;>
    simp [tri_apply, h01, h10, h20, h21, h22, ht0, ht] <;> simp [e]

end OMA.Mo370088Counterexample

open OMA.S_mo_370088 OMA.Mo370088Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370088.main) := by
  intro h
  have hl : line ≠ ⊤ := by
    intro he
    have hm : e 1 ∈ line := he.symm ▸ Submodule.mem_top
    have hz : e 1 1 = 0 := hm.1
    simp [e] at hz
  rcases h K 3 (by decide) q line hl middle middle_special middle_connected stab_middle with hL | hS
  · have hm : tri 1 1 0 ∈ (middle : Set G) := ⟨1, 1, 0, rfl⟩
    rw [hL] at hm
    have he : e 0 ∈ line := by
      change e 0 1 = 0 ∧ e 0 2 = 0
      simp [e]
    have hz : tri 1 1 0 (e 0) 2 = 0 := (hm.2 _ he).2
    simp [tri_apply, e] at hz
  · have hm : flip ∈ specialOrthogonal q := by
      constructor
      · intro v
        change flip v 0 * flip v 1 = v 0 * v 1
        simp [flip_apply, mul_comm]
      · rw [det_entries, Matrix.det_fin_three]
        simp [flip_apply, e]
    rw [← hS] at hm
    obtain ⟨t, a, b, ht⟩ := hm
    have hz := congrArg (fun g : G => g (e 0) 1) ht
    simp [flip_apply, tri_apply, e] at hz
