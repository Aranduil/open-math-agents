import OMAStatements.S_mo_454096

namespace OMA.S_mo_454096

open NumberField

variable {K : Type*} [Field K] [NumberField K] {m n : ℕ}

lemma entry_norm_le (A : Matrix (Fin m) (Fin n) (𝓞 K))
    (i : Fin m) (j : Fin n) (σ : K →+* ℂ) :
    ‖σ (A i j : K)‖ ≤ archimedeanNorm A := by
  classical
  let _ := Fintype.ofFinite (K →+* ℂ)
  unfold archimedeanNorm
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ σ))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j))
  exact le_rfl

theorem countedMatrices_finite (K : Type*) [Field K] [NumberField K] (m n k : ℕ) (T : ℝ) :
    (countedMatrices K m n k T).Finite := by
  let S := {x : K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ T}
  have : Finite S := Embeddings.finite_of_norm_le K ℂ T
  let f : countedMatrices K m n k T → Fin m → Fin n → S :=
    fun A i j => ⟨(A.val i j : K), (A.val i j).property,
      fun σ => (entry_norm_le A.val i j σ).trans A.property.2⟩
  apply Finite.of_injective f
  intro A B h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact RingOfIntegers.ext (congrArg (fun x : S => x.val) (congrFun (congrFun h i) j))

omit [NumberField K] in
/-- A block reducing to the identity modulo a proper ideal forces full row rank. -/
lemma rank_block {k : ℕ} (hkn : k ≤ n) (e : Fin k ↪ Fin m)
    (r : Fin m → Fin k) (hr : Function.LeftInverse r e)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (A : Matrix (Fin k) (Fin n) (𝓞 K))
    (h : ∀ i j : Fin k, Ideal.Quotient.mk P (A i (Fin.castLE hkn j)) =
      if i = j then 1 else 0) :
    ((A.submatrix r id).map (fun a => (a : K))).rank = k := by
  let D := A.submatrix id (Fin.castLE hkn)
  let f := algebraMap (𝓞 K) K
  have hD : (Ideal.Quotient.mk P).mapMatrix D = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    exact h i j
  have hd : D.det ≠ 0 := by
    intro hd
    have he := (Ideal.Quotient.mk P).map_det D
    rw [hd, map_zero, hD, Matrix.det_one] at he
    exact zero_ne_one he
  have hd' : (f.mapMatrix D).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun hh => hd (RingOfIntegers.ext (show (D.det : K) = (↑(0 : 𝓞 K) : K) from
      hh.trans (map_zero f).symm))
  let B := (A.map f).submatrix r id
  change B.rank = k
  apply le_antisymm ((Matrix.rank_submatrix_le (A.map f) r id).trans (Matrix.rank_le_height _))
  have he : B.submatrix e (Fin.castLE hkn) = f.mapMatrix D := by
    apply Matrix.ext
    intro i j
    change f (A (r (e i)) (Fin.castLE hkn j)) = f (A i (Fin.castLE hkn j))
    rw [hr i]
  have hh := Matrix.rank_submatrix_le B e (Fin.castLE hkn)
  rwa [he, Matrix.rank_of_det_ne_zero hd', Fintype.card_fin] at hh

open scoped BigOperators

lemma norm_bound_of_entries (A : Matrix (Fin m) (Fin n) (𝓞 K)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ (σ : K →+* ℂ) i j, ‖σ (A i j : K)‖ ≤ R) :
    archimedeanNorm A ≤ Real.sqrt ((Module.finrank ℚ K : ℝ) * m * n) * R := by
  classical
  unfold archimedeanNorm
  rw [Subsingleton.elim (Fintype.ofFinite (K →+* ℂ)) (Embeddings.instFintypeRingHom K ℂ)]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun σ _ =>
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h σ i j) 2)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Embeddings.card, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hR]

lemma ideal_boxes (P : Ideal (𝓞 K)) [P.IsMaximal] :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ g : (Fin (Module.finrank ℚ K) → Fin N) → 𝓞 K, Function.Injective g ∧
        (∀ x, g x ∈ P) ∧ ∀ x (σ : K →+* ℂ), ‖σ (g x : K)‖ ≤ C * N := by
  classical
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (NeZero.ne P)
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  let F := fun σ : K →+* ℂ => σ.comp (algebraMap (𝓞 K) K)
  let w := fun σ => ∑ i, ‖F σ (a * b i)‖
  have hw : ∀ σ, 0 ≤ w σ := fun σ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hw' : 0 ≤ ∑ σ, w σ := Finset.sum_nonneg fun σ _ => hw σ
  refine ⟨(∑ σ, w σ) + 1, by linarith, ?_⟩
  intro N _
  let z := fun (x : Fin (Module.finrank ℚ K) → Fin N) i => ((x i).val : ℤ)
  refine ⟨fun x => a * b.equivFun.symm (z x), ?_, fun x => P.mul_mem_right _ ha, ?_⟩
  · intro x y hxy
    have hh := b.equivFun.symm.injective (mul_left_cancel₀ ha0 hxy)
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun hh i)
  intro x σ
  change ‖F σ (a * b.equivFun.symm (z x))‖ ≤ _
  rw [Module.Basis.equivFun_symm_apply, Finset.mul_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := w σ * N) ?_ (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := w) (fun τ _ => hw τ) (Finset.mem_univ σ)).trans
      (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg N))
  unfold w
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [zsmul_eq_mul, mul_left_comm, map_mul, map_intCast, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [z, Int.cast_natCast, Complex.norm_natCast]
  exact_mod_cast (x i).isLt.le

/-- A family of the expected order of magnitude, obtained by prescribing one
minor modulo a maximal ideal and repeating rows outside that minor. -/
theorem count_lower_bound (K : Type*) [Field K] [NumberField K] (m n k : ℕ)
    (hk : 0 < k) (hm : k ≤ m) (hn : m < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N →
      N ^ (k * n * Module.finrank ℚ K) ≤ (countedMatrices K m n k (D * N)).ncard := by
  classical
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 K)
  obtain ⟨C, hC, hbox⟩ := ideal_boxes P
  let d := Module.finrank ℚ K
  let L := Real.sqrt ((d : ℝ) * m * n)
  have hd : 0 < d := Module.finrank_pos
  have hm' : 0 < m := hk.trans_le hm
  have hn' : 0 < n := hm'.trans hn
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L * (C + 1), by positivity, ?_⟩
  intro N hN
  obtain ⟨g, hg, hmem, hnorm⟩ := hbox N hN
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let e := Fin.castLEEmb hm
  let r := Function.invFun e
  have hr : Function.LeftInverse r e := Function.leftInverse_invFun e.injective
  let X := Fin k → Fin n → Fin d → Fin N
  let A (x : X) : Matrix (Fin k) (Fin n) (𝓞 K) :=
    Matrix.of fun i j => g (x i j) + if i.val = j.val then 1 else 0
  have hA (x : X) : (A x).submatrix r id ∈
      countedMatrices K m n k (L * (C + 1) * N) := by
    constructor
    · apply rank_block (hm.trans hn.le) e r hr P
      intro i j
      simp only [A, Matrix.of_apply, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
        (hmem _), zero_add, Fin.val_castLE, Fin.val_inj, apply_ite, map_one, map_zero]
      by_cases hij : i = j <;> simp [hij]
    · rw [mul_assoc]
      apply norm_bound_of_entries _ (by positivity)
      intro σ i j
      let F := σ.comp (algebraMap (𝓞 K) K)
      change ‖F (g (x (r i) j) + if (r i).val = j.val then 1 else 0)‖ ≤ _
      rw [map_add, add_mul, one_mul]
      refine (norm_add_le _ _).trans (add_le_add (hnorm _ σ) ?_)
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      split
      · simpa using hN'
      · simp
  let f : X → countedMatrices K m n k (L * (C + 1) * N) :=
    fun x => ⟨_, hA x⟩
  have hf : Function.Injective f := by
    intro x y hxy
    funext i j
    apply hg
    have hh := congrArg (fun M => M (e i) j) (congrArg Subtype.val hxy)
    change g (x (r (e i)) j) + (if (r (e i)).val = j.val then 1 else 0) =
      g (y (r (e i)) j) + (if (r (e i)).val = j.val then 1 else 0) at hh
    rw [hr i] at hh
    exact add_right_cancel hh
  have : Finite (countedMatrices K m n k (L * (C + 1) * N)) := countedMatrices_finite _ _ _ _ _
  have hh := Nat.card_le_card_of_injective f hf
  have hx : Nat.card X = N ^ (k * n * d) := by
    simp only [X, Nat.card_fun, Nat.card_fin, ← pow_mul]
    congr 1
    ring
  rwa [hx, Nat.card_coe_set_eq] at hh

open Filter Topology

/-- Any asymptotic with an error tending to zero has positive leading term. -/
theorem leading_term_pos (K : Type*) [Field K] [NumberField K] (m n k : ℕ)
    (hk : 0 < k) (hm : k ≤ m) (hn : m < n)
    (C : ℝ) (E : ℝ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ T : ℝ in atTop,
      |((countedMatrices K m n k T).ncard : ℝ) / T ^ (k * n * Module.finrank ℚ K) - C| ≤ E T) :
    0 < C := by
  obtain ⟨D, hD, hlow⟩ := count_lower_bound K m n k hk hm hn
  let p := k * n * Module.finrank ℚ K
  have hlim : Tendsto (fun N : ℕ => D * (N : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hD).mpr tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun N : ℕ => C + E (D * N)) atTop (𝓝 C) := by
    simpa only [Function.comp_def, add_zero] using (hE.comp hlim).const_add C
  apply lt_of_lt_of_le (show (0 : ℝ) < 1 / D ^ p by positivity)
  apply ge_of_tendsto hlim'
  filter_upwards [eventually_gt_atTop 0, hlim.eventually h] with N hN hT
  have hb : (N : ℝ) ^ p ≤ (countedMatrices K m n k (D * N)).ncard := by
    exact_mod_cast hlow N hN
  calc
    (1 : ℝ) / D ^ p = (N : ℝ) ^ p / (D * N) ^ p := by
      rw [mul_pow]
      field_simp
    _ ≤ ((countedMatrices K m n k (D * N)).ncard : ℝ) / (D * N) ^ p :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ C + E (D * N) := by
      rw [add_comm]
      exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) hT)

lemma error_tends_to_zero (B : ℝ) (q : Prop) [Decidable q] :
    Tendsto (fun T : ℝ => B / T * (if q then Real.log T else 1)) atTop (𝓝 0) := by
  by_cases h : q
  · simp only [if_pos h]
    have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul B
    simp only [id_eq, mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    ring
  · simp only [if_neg h, mul_one]
    exact tendsto_const_nhds.div_atTop tendsto_id

universe u

/-- The quantitative asymptotic only needs to hold eventually. The main
coefficient in this hypothesis is allowed to be any real number. -/
theorem of_eventual_estimate
    (estimate : ∀ (K : Type u) [Field K] [NumberField K] (m n k : ℕ),
      0 < k → k ≤ m → m < n →
      ∃ C B : ℝ, ∀ᶠ T : ℝ in atTop,
        let d := Module.finrank ℚ K
        |((countedMatrices K m n k T).ncard : ℝ) / T ^ (k * n * d) - C| ≤
          B / T * (if d = 1 ∧ k = 1 ∧ m + 1 = n then Real.log T else 1)) :
    type_of% @OMA.S_mo_454096.main.{u} := by
  intro K _ _ m n k hk hm hn
  refine ⟨countedMatrices_finite K m n k, ?_⟩
  obtain ⟨C, B, h⟩ := estimate K m n k hk hm hn
  let d := Module.finrank ℚ K
  let q := d = 1 ∧ k = 1 ∧ m + 1 = n
  let w := fun T : ℝ => if q then Real.log T else 1
  have hC := leading_term_pos K m n k hk hm hn C _ (error_tends_to_zero B q) h
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  let a := min (Real.log 2) 1
  have ha : 0 < a := lt_min (Real.log_pos (by norm_num)) zero_lt_one
  let M := ((countedMatrices K m n k R).ncard : ℝ) + C
  have hM : 0 ≤ M := by unfold M; positivity
  let B' := max 1 (max B (M / a * R))
  refine ⟨C, B', hC, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro T hT
  have hT' : 0 < T := by linarith
  have hw : a ≤ w T := by
    unfold w
    split
    · exact (min_le_left _ _).trans (Real.log_le_log (by norm_num) hT)
    · exact min_le_right _ _
  by_cases hTR : R ≤ T
  · have hBB : B ≤ B' := le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (hR T hTR) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hBB hT'.le) (ha.le.trans hw))
  have hsub : countedMatrices K m n k T ⊆ countedMatrices K m n k R :=
    fun _ hx => ⟨hx.1, hx.2.trans (le_of_not_ge hTR)⟩
  have hcard := Set.ncard_le_ncard hsub (countedMatrices_finite K m n k R)
  have hbound : (countedMatrices K m n k T).ncard / T ^ (k * n * d) ≤
      ((countedMatrices K m n k R).ncard : ℝ) := by
    refine (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ T))).trans ?_
    exact_mod_cast hcard
  have hupper : M / a ≤ B' / T := by
    apply (le_div_iff₀ hT').mpr
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge hTR) (div_nonneg hM ha.le)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  calc
    |((countedMatrices K m n k T).ncard : ℝ) / T ^ (k * n * d) - C| ≤ M := by
      have hnneg : 0 ≤ ((countedMatrices K m n k T).ncard : ℝ) / T ^ (k * n * d) := by
        positivity
      unfold M
      rw [abs_le]
      constructor <;> linarith
    _ = M / a * a := (div_mul_cancel₀ _ ha.ne').symm
    _ ≤ B' / T * w T := mul_le_mul hupper hw ha.le ((div_nonneg hM ha.le).trans hupper)

end OMA.S_mo_454096

noncomputable section
open NumberField Submodule Filter Topology
open Module (finrank)
open scoped Classical
namespace Layers

variable {K : Type*} [Field K] [NumberField K] {m n k : ℕ}
abbrev Vec (K : Type*) (m : ℕ) := Fin m → K
abbrev Space (K : Type*) [Field K] (m : ℕ) := Submodule K (Vec K m)
abbrev Cols (K : Type*) (m n : ℕ) := Fin n → Vec K m
abbrev deg (K : Type*) [Field K] [NumberField K] := finrank ℚ K

def lat (V : Space K m) : Submodule ℤ (Vec K m) where
  carrier := {x | x ∈ V ∧ ∀ i, IsIntegral ℤ (x i)}
  zero_mem' := ⟨V.zero_mem, fun _ => isIntegral_zero⟩
  add_mem' := fun hx hy => ⟨V.add_mem hx.1 hy.1, fun i => (hx.2 i).add (hy.2 i)⟩
  smul_mem' := fun z _ hx => ⟨V.smul_of_tower_mem z hx.1, fun i => (hx.2 i).smul z⟩

def Small (x : Vec K m) (T : ℝ) := ∀ (i : Fin m) (σ : K →+* ℂ), ‖σ (x i)‖ ≤ T

def box (V : Space K m) (T : ℝ) : Set (Vec K m) := {x | x ∈ lat V ∧ Small x T}
def cnt (V : Space K m) (T : ℝ) : ℝ := (box V T).ncard
def Full (V : Space K m) (T : ℝ) := span K (box V T) = V
variable {V W : Space K m} {T U R S : ℝ} {x y : Vec K m}

lemma box_fin (V : Space K m) (T : ℝ) : (box V T).Finite := by
  let s := {z : K | IsIntegral ℤ z ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ T}
  have : Finite s := Embeddings.finite_of_norm_le K ℂ T
  let f : box V T → Fin m → s := fun a i => ⟨a.val i, a.property.1.2 i, a.property.2 i⟩
  exact Finite.of_injective f fun a b h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i))

omit [NumberField K] in
lemma box_mono (h : T ≤ U) : box V T ⊆ box V U :=
  fun _ hx => ⟨hx.1, fun i σ => (hx.2 i σ).trans h⟩

omit [NumberField K] in
lemma cnt_nn (V : Space K m) (T : ℝ) : 0 ≤ cnt V T := Nat.cast_nonneg _

lemma cnt_mono (V : Space K m) (h : T ≤ U) : cnt V T ≤ cnt V U :=
  Nat.cast_le.mpr (Set.ncard_le_ncard (box_mono h) (box_fin _ _))

omit [NumberField K] in
lemma box_zero (V : Space K m) (h : 0 ≤ T) : 0 ∈ box V T :=
  ⟨(lat V).zero_mem, fun i σ => by simpa using h⟩

lemma cnt_one (V : Space K m) (h : 0 ≤ T) : 1 ≤ cnt V T :=
  by unfold cnt; exact_mod_cast Nat.succ_le_of_lt ((Set.ncard_pos (box_fin V T)).mpr ⟨0, box_zero V h⟩)

lemma box_add (hx : x ∈ box V T) (hy : y ∈ box V U) : x + y ∈ box V (T+U) :=
  ⟨(lat V).add_mem hx.1 hy.1, fun i σ => by
    rw [Pi.add_apply, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 i σ) (hy.2 i σ))⟩

omit [NumberField K] in
lemma span_le_box (V : Space K m) (T : ℝ) : span K (box V T) ≤ V :=
  span_le.mpr fun _ hx => hx.1.1

omit [NumberField K] in
lemma Full.mono (h : Full V T) (htu : T ≤ U) : Full V U :=
  le_antisymm (span_le_box _ _) (le_trans (ge_of_eq h) (span_mono (box_mono htu)))

instance latFinite (V : Space K m) : Module.Finite ℤ (lat V) := by
  let f : lat V →ₗ[ℤ] (Fin m → 𝓞 K) :=
    { toFun := fun x i => ⟨x.val i, x.property.2 i⟩
      map_add' := fun _ _ => funext fun _ => RingOfIntegers.ext rfl
      map_smul' := fun _ _ => funext fun _ => RingOfIntegers.ext rfl }
  exact Module.Finite.of_injective f fun a b h => Subtype.ext (funext fun i =>
    congrArg (fun z : 𝓞 K => (z : K)) (congrFun h i))

instance latFree (V : Space K m) : Module.Free ℤ (lat V) :=
  Module.free_of_finite_type_torsion_free'

abbrev Mod (V : Space K m) (q : ℕ) := (lat V) ⧸ (nsmulAddMonoidHom (α := lat V) q).range
def res (V : Space K m) (q : ℕ) : lat V →+ Mod V q := QuotientAddGroup.mk' _

lemma modcard (V : Space K m) (q : ℕ) :
    Nat.card (Mod V q) = q ^ finrank ℤ (lat V) := AddSubgroup.index_range_nsmul _ _

lemma modfin (V : Space K m) {q : ℕ} (hq : 0 < q) : Finite (Mod V q) :=
  Nat.finite_of_card_ne_zero (by rw [modcard]; positivity)

omit [NumberField K] in
lemma res_eq {q : ℕ} (a b : lat V) :
    res V q a = res V q b ↔ ∃ z : lat V, q • z.val = a.val - b.val := by
  change QuotientAddGroup.mk a = (QuotientAddGroup.mk b : Mod V q) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact ⟨fun ⟨z,hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z,hz⟩ => ⟨z, Subtype.ext hz⟩⟩

lemma lat_le (V : Space K m) :
    span ℚ (lat V : Set (Vec K m)) ≤ V.restrictScalars ℚ :=
  span_le.mpr fun _ hx => hx.1

lemma dimQ (V : Space K m) :
    finrank ℚ (V.restrictScalars ℚ) = deg K * finrank K V :=
  (Module.finrank_mul_finrank ℚ K V).symm

lemma dim_le (V : Space K m) : finrank ℤ (lat V) ≤ deg K * finrank K V := by
  rw [← finrank_span_eq_finrank ℚ, ← dimQ]
  exact finrank_mono (lat_le V)

lemma dim_ambient (V : Space K m) : finrank K V ≤ m := by
  simpa [Vec, Module.finrank_pi] using V.finrank_le

lemma tiny (hx : x ∈ box V T) (hT : T < 1) : x = 0 := by
  funext i
  by_contra h
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨x i, hx.1.2 i⟩)
    (fun hh => h (congrArg (fun z : 𝓞 K => (z : K)) hh))
  exact hT.not_ge (hσ.trans (hx.2 i σ))

omit [NumberField K] in
lemma scale_small (x : Vec K m) (q : ℕ) (i : Fin m) (σ : K →+* ℂ) :
    ‖σ ((q • x) i)‖ = q * ‖σ (x i)‖ := by
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]

/-- Count in each residue class by subtracting one of its members. -/
lemma shrink (V : Space K m) {q : ℕ} (hq : 0 < q) (hT : 0 ≤ T) (hs : T + T ≤ q * S) :
    cnt V T ≤ (q : ℝ) ^ (deg K * finrank K V) * cnt V S := by
  have : Nonempty (box V T) := ⟨⟨0, box_zero V hT⟩⟩
  let f (a : box V T) := res V q ⟨a.val, a.property.1⟩
  let g := Function.invFun f
  have h (a : box V T) : ∃ z : box V S, q • z.val = a.val - (g (f a)).val := by
    let b := g (f a)
    obtain ⟨z,hz⟩ := (res_eq (q := q) (V := V) ⟨a.val, a.property.1⟩
      ⟨b.val,b.property.1⟩).mp (show f b = f a from Function.invFun_eq ⟨a,rfl⟩).symm
    refine ⟨⟨z.val,z.property,?_⟩,hz⟩
    intro i σ
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hq : (0 : ℝ) < q)
    rw [← scale_small, hz, Pi.sub_apply, map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (a.property.2 i σ) (b.property.2 i σ)).trans hs)
  choose z hz using h
  have hf : Function.Injective (fun a => (f a, z a)) := by
    intro a b he
    obtain ⟨he,hz'⟩ := Prod.mk.inj he
    have hh := hz a
    rw [he, hz', hz] at hh
    exact Subtype.ext (sub_left_inj.mp hh.symm)
  have hfq := modfin V hq
  have hfs : Finite (box V S) := box_fin V S
  have hc := Nat.card_le_card_of_injective _ hf
  rw [Nat.card_prod, modcard, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  have hn := hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (dim_le V)))
  unfold cnt
  exact_mod_cast hn

def Wt (V : Space K m) (R : ℝ) := cnt V R / R ^ (deg K * finrank K V)

lemma wt_nn (V : Space K m) (h : 0 < R) : 0 ≤ Wt V R :=
  div_nonneg (cnt_nn _ _) (by positivity)

lemma growth (V : Space K m) (hR : 0 < R) (ht : R/2 ≤ T) :
    Wt V T ≤ 4 ^ (deg K * m) * Wt V R := by
  have ht' : 0 < T := by linarith
  let q := ⌈(T+T)/R⌉₊
  have hl := Nat.le_ceil ((T+T)/R)
  have hq : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hu : (q : ℝ) ≤ 4 * (T/R) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (T+T)/R)
    have h1 : 1 ≤ (T+T)/R := (one_le_div hR).mpr (by linarith)
    unfold q
    rw [add_div] at hh h1 ⊢
    linarith
  have hh := shrink V hq ht'.le ((div_le_iff₀ hR).mp hl)
  let p := deg K * finrank K V
  calc
    Wt V T ≤ ((4 * (T/R))^p * cnt V R) / T^p :=
      div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hu _) (cnt_nn _ _))) (by positivity)
    _ = 4^p * Wt V R := by
      unfold Wt
      rw [mul_pow, div_pow]
      change _ = _ * (_ / R ^ p)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left _ (dim_ambient V))) (wt_nn _ hR)

lemma ambient (K : Type*) [Field K] [NumberField K] (m : ℕ) (hR : 1 ≤ R) :
    cnt (⊤ : Space K m) (2*R) ≤ 16 ^ (deg K*m) * R ^ (deg K*m) := by
  let V : Space K m := ⊤
  have h : box V (1/2) = {0} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨box_zero _ (by norm_num), fun _ hx => tiny hx (by norm_num)⟩
  have e : finrank K V = m := by simp [V, Vec]
  have hh := growth V (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2/2 ≤ 2*R by linarith)
  unfold Wt cnt at hh
  rw [h, e, Set.ncard_singleton, Nat.cast_one, div_pow, one_pow, one_div, one_div, inv_inv] at hh
  have hr : 0 < R := by linarith
  refine ((div_le_iff₀ (by positivity)).mp hh).trans_eq ?_
  rw [← mul_pow, ← mul_pow, ← mul_pow]
  ring_nf

def H (K : Type*) [Field K] [NumberField K] : ℝ :=
  1 + ∑ j, ∑ σ : K →+* ℂ, ‖σ (integralBasis K j)‖

lemma Hbound (K : Type*) [Field K] [NumberField K] (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K))
    (σ : K →+* ℂ) : ‖σ (integralBasis K j)‖ ≤ H K := by
  unfold H
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ (integralBasis K j)‖) (fun _ _ => by positivity) (Finset.mem_univ σ)

lemma Hpos (K : Type*) [Field K] [NumberField K] : 0 < H K := by unfold H; positivity

lemma fullQ (h : Full V R) (_hr : 0 < R) :
    span ℚ (box V (H K * R)) = V.restrictScalars ℚ := by
  let P := span ℚ (box V (H K * R))
  refine le_antisymm (span_le.mpr fun _ hx => hx.1.1) ?_
  intro x hx
  have hx' : x ∈ span K (box V R) := by rw [show span K _ = V from h]; exact hx
  suffices ∀ c : K, c • x ∈ P by simpa using this 1
  clear hx
  induction hx' using span_induction with
  | zero => simp
  | add a b _ _ ha hb => exact fun c => by rw [smul_add]; exact P.add_mem (ha c) (hb c)
  | smul a b _ hb => exact fun c => by rw [smul_smul]; exact hb _
  | mem y hy =>
    intro c
    rw [← (integralBasis K).sum_repr c, Finset.sum_smul]
    refine P.sum_mem fun j _ => ?_
    rw [smul_assoc]
    apply P.smul_mem
    apply subset_span
    refine ⟨⟨V.smul_mem _ hy.1.1, fun i => ?_⟩, fun i σ => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, integralBasis_apply]
      exact (RingOfIntegers.basis K j).property.mul (hy.1.2 i)
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]
      exact mul_le_mul (Hbound K j σ) (hy.2 i σ) (norm_nonneg _) (Hpos _).le

lemma dim_full (h : Full V R) (hr : 0 < R) :
    finrank ℤ (lat V) = deg K * finrank K V := by
  refine le_antisymm (dim_le V) ?_
  rw [← dimQ, ← finrank_span_eq_finrank ℚ (lat V), ← fullQ h hr]
  exact finrank_mono (span_mono (fun _ hx => hx.1))

def radius (K : Type*) [Field K] [NumberField K] (m : ℕ) : ℝ :=
  (deg K * m : ℕ) * H K

lemma radius_nn (K : Type*) [Field K] [NumberField K] (m : ℕ) : 0 ≤ radius K m :=
  mul_nonneg (Nat.cast_nonneg _) (Hpos _).le

lemma roundCoeff (a : ℚ) (q : ℕ) (hq : 0 < q) :
    ∃ z : ℤ, ‖((a - q * (z : ℚ) : ℚ) : ℂ)‖ ≤ q := by
  let z := ⌊a / q⌋
  have hqp : (0 : ℚ) < q := by positivity
  have h1 : (z : ℚ) * q ≤ a := (le_div_iff₀ hqp).mp (Int.floor_le _)
  have h2 : a < ((z : ℚ)+1) * q := (div_lt_iff₀ hqp).mp (Int.lt_floor_add_one _)
  refine ⟨z, ?_⟩
  rw [Complex.norm_ratCast, abs_le]
  constructor
  · exact_mod_cast (by linarith : -(q : ℚ) ≤ a - q * (z : ℚ))
  · exact_mod_cast (by linarith : a - q * (z : ℚ) ≤ q)

lemma rep_exists (h : Full V R) (hr : 0 < R) {q : ℕ} (hq : 0 < q) (u : Mod V q) :
    ∃ a : lat V, res V q a = u ∧ Small a.val (q * (radius K m * R)) := by
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℚ (box V (H K * R))
  rw [fullQ h hr] at hs
  let := ((box_fin V _).subset hb).fintype
  have hc : Fintype.card b ≤ deg K * m := by
    have he := linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [Set.finrank, Subtype.range_coe, hs, dimQ] at he
    exact he.trans_le (Nat.mul_le_mul_left _ (dim_ambient V))
  obtain ⟨x,rfl⟩ := (show Function.Surjective (res V q) from QuotientAddGroup.mk'_surjective _) u
  have hx : x.val ∈ span ℚ b := hs.symm ▸ (show x.val ∈ V.restrictScalars ℚ from x.property.1)
  obtain ⟨c,hc'⟩ := mem_span_iff_of_fintype.mp hx
  choose z hz using fun j => roundCoeff (c j) q hq
  let y := ∑ j : b, z j • j.val
  have hy : y ∈ lat V := (lat V).sum_mem (fun j _ => (lat V).smul_mem _ (hb j.property).1)
  refine ⟨x - q • (⟨y,hy⟩ : lat V), (res_eq _ _).mpr ⟨-⟨y,hy⟩, ?_⟩, ?_⟩
  · change q • (-y) = x.val - q • y - x.val
    rw [smul_neg]; abel
  change Small (x.val - q • y) _
  have eqn : x.val - q • y = ∑ j : b, (c j - q * (z j : ℚ)) • j.val := by
    rw [← hc']
    unfold y
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_smul, mul_smul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
  rw [eqn]
  intro i σ
  rw [Finset.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (q : ℝ) * (H K * R))
    (fun j _ => ?_)).trans ?_)
  · rw [Pi.smul_apply, ← Rat.cast_smul_eq_qsmul K, smul_eq_mul, map_mul, map_ratCast, norm_mul]
    exact mul_le_mul (hz j) ((hb j.property).2 i σ) (norm_nonneg _) (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hp := Hpos K
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (by positivity :
      0 ≤ (q : ℝ) * (H K * R))).trans_eq ?_
    unfold radius
    ring

def arch (A : Cols K m n) :
    EuclideanSpace ℂ ((K →+* ℂ) × Fin m × Fin n) :=
  WithLp.toLp 2 fun t => t.1 (A t.2.2 t.2.1)

lemma arch_add (A B : Cols K m n) : arch (A+B) = arch A + arch B := by
  ext t
  simp [arch]

lemma arch_sub (A B : Cols K m n) : arch (A-B) = arch A - arch B := by
  ext t
  simp [arch]

lemma arch_nsmul (A : Cols K m n) (q : ℕ) : ‖arch (q • A)‖ = q * ‖arch A‖ := by
  have h : arch (q • A) = q • arch A := by
    ext t
    simp [arch]
  rw [h, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]

def factor (K : Type*) [Field K] [NumberField K] (m n : ℕ) : ℝ :=
  Real.sqrt ((deg K : ℝ) * m * n)

lemma factor_nn (K : Type*) [Field K] [NumberField K] (m n : ℕ) :
    0 ≤ factor K m n := Real.sqrt_nonneg _

lemma arch_bound {A : Cols K m n} (h : ∀ j, Small (A j) T) (ht : 0 ≤ T) :
    ‖arch A‖ ≤ factor K m n * T := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h t.2.2 t.2.1 t.1) 2)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Embeddings.card,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq ht]
  exact le_rfl

def balls (V : Space K m) (n : ℕ) (T : ℝ) : Set (Cols K m n) :=
  {A | (∀ j, A j ∈ lat V) ∧ ‖arch A‖ ≤ T}

def cs (A : Cols K m n) : Space K m := span K (Set.range A)
def good (V : Space K m) (n : ℕ) (T : ℝ) := {A ∈ balls V n T | cs A = V}
def F (V : Space K m) (n : ℕ) (T : ℝ) : ℝ := (balls V n T).ncard
def G (V : Space K m) (n : ℕ) (T : ℝ) : ℝ := (good V n T).ncard

lemma cols_box {A : Cols K m n} (ha : A ∈ balls V n T) (j : Fin n) :
    A j ∈ box V T :=
  ⟨ha.1 j, fun i σ => (PiLp.norm_apply_le (arch A) (σ,i,j)).trans ha.2⟩

lemma full_good {A : Cols K m n} (ha : A ∈ good V n T) : Full V T := by
  refine le_antisymm (span_le_box _ _) (ha.2.ge.trans (span_mono ?_))
  rintro _ ⟨j,rfl⟩
  exact cols_box ha.1 j

lemma balls_fin (V : Space K m) (n : ℕ) (T : ℝ) : (balls V n T).Finite := by
  have hf : Finite (box V T) := box_fin _ _
  exact Finite.of_injective (fun a : balls V n T => fun j => (⟨a.val j, cols_box a.property j⟩ :
    box V T)) (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

lemma good_fin (V : Space K m) (n : ℕ) (T : ℝ) : (good V n T).Finite :=
  (balls_fin _ _ _).subset fun _ ha => ha.1

lemma F_bound (V : Space K m) (n : ℕ) (T : ℝ) : F V n T ≤ cnt V T ^ n := by
  have hf : Finite (box V T) := box_fin _ _
  have h := Nat.card_le_card_of_injective (fun a : balls V n T => fun j =>
    (⟨a.val j, cols_box a.property j⟩ : box V T)) (fun _ _ he =>
      Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i)))
  rw [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_fin] at h
  unfold F cnt
  exact_mod_cast h

lemma G_le (V : Space K m) (n : ℕ) (T : ℝ) : G V n T ≤ F V n T :=
  Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ ha => ha.1) (balls_fin _ _ _))

abbrev Digit (V : Space K m) (n q : ℕ) := Fin n → Mod V q

def E (K : Type*) [Field K] [NumberField K] (m n : ℕ) : ℝ :=
  1 + factor K m n * radius K m
lemma Eone (K : Type*) [Field K] [NumberField K] (m n : ℕ) : 1 ≤ E K m n :=
  le_add_of_nonneg_right (mul_nonneg (factor_nn _ _ _) (radius_nn _ _))

lemma cancel_vec {q : ℕ} (hq : 0 < q) (h : q • x = q • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at h
  exact smul_right_injective _ (by exact_mod_cast hq.ne' : (q : K) ≠ 0) h

lemma digit_card (h : Full V R) (hr : 0 < R) (n q : ℕ) :
    Nat.card (Digit V n q) = q ^ (deg K * finrank K V * n) := by
  rw [Digit, Nat.card_fun, modcard, dim_full h hr, Nat.card_fin, ← pow_mul]

lemma digit_lift (h : Full V R) (hr : 0 < R) (n : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ e : Digit V n q → Cols K m n, ∀ u,
      (∃ he : ∀ j, e u j ∈ lat V, ∀ j, res V q ⟨e u j, he j⟩ = u j) ∧
      ‖arch (e u)‖ ≤ q * (E K m n * R) := by
  choose a ha hb using rep_exists h hr hq
  refine ⟨fun u j => (a (u j)).val, fun u => ⟨⟨fun j => (a (u j)).property,
    fun j => ha _⟩, ?_⟩⟩
  have := radius_nn K m
  refine (arch_bound (fun j => hb (u j)) (by positivity)).trans ?_
  unfold E
  nlinarith [show 0 ≤ (q : ℝ) * R by positivity]

lemma lift_lower (h : Full V R) (hr : 0 < R) {q : ℕ} (hq : 0 < q)
    (hTU : q * (T + E K m n * R) ≤ U) :
    (q : ℝ) ^ (deg K * finrank K V * n) * F V n T ≤ F V n U := by
  obtain ⟨e,he⟩ := digit_lift h hr n hq
  let f (p : Digit V n q × balls V n T) := q • p.2.val + e p.1
  have hf (p) : f p ∈ balls V n U := by
    obtain ⟨⟨ha,-⟩,hb⟩ := he p.1
    refine ⟨fun j => (lat V).add_mem ((lat V).smul_of_tower_mem q (p.2.property.1 j)) (ha j), ?_⟩
    unfold f
    rw [arch_add]
    apply (norm_add_le _ _).trans
    rw [arch_nsmul]
    rw [mul_add] at hTU
    exact (add_le_add (mul_le_mul_of_nonneg_left p.2.property.2 (by positivity)) hb).trans hTU
  have hi : Function.Injective (fun p => (⟨f p,hf p⟩ : balls V n U)) := by
    rintro ⟨u,a⟩ ⟨v,b⟩ heq
    have hh : q • a.val + e u = q • b.val + e v := congrArg Subtype.val heq
    obtain ⟨hu,hru⟩ := (he u).1
    obtain ⟨hv,hrv⟩ := (he v).1
    have huv : u = v := by
      funext j
      rw [← hru j, ← hrv j]
      apply (res_eq _ _).mpr
      refine ⟨⟨b.val j - a.val j, (lat V).sub_mem (b.property.1 j) (a.property.1 j)⟩, ?_⟩
      change q • (b.val j - a.val j) = e u j - e v j
      have hh' : q • a.val j + e u j = q • b.val j + e v j := congrFun hh j
      rw [smul_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (e u j), hh'])
    subst v
    have hab := add_right_cancel hh
    exact Prod.ext rfl (Subtype.ext (funext fun j => cancel_vec hq (congrFun hab j)))
  have hu : Finite (balls V n U) := balls_fin _ _ _
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod, digit_card h hr, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  unfold F
  exact_mod_cast hc

def spaces (K : Type*) [Field K] (m k : ℕ) (R : ℝ) [NumberField K] : Finset (Space K m) :=
  (show {V : Space K m | finrank K V = k ∧ Full V R}.Finite from
    ((box_fin (⊤ : Space K m) R).finite_subsets.image (span K)).subset (by
      intro V h
      exact ⟨box V R, fun x hx => ⟨⟨mem_top, hx.1.2⟩,hx.2⟩, h.2⟩)).toFinset

@[simp] lemma mem_spaces : V ∈ spaces K m k R ↔ finrank K V = k ∧ Full V R :=
  Set.Finite.mem_toFinset _

def fresh (K : Type*) [Field K] [NumberField K] (m k : ℕ) (R : ℝ) :=
  spaces K m k R \ spaces K m k (R/2)

lemma mem_fresh : V ∈ fresh K m k R ↔ finrank K V = k ∧ Full V R ∧ ¬ Full V (R/2) := by
  simp only [fresh, Finset.mem_sdiff, mem_spaces]
  tauto

omit [NumberField K] in
lemma outside (h : Full V R) (hW : ¬ V ≤ W) : ∃ x ∈ box V R, x ∉ W := by
  by_contra! hn
  exact hW ((show V = span K (box V R) from Eq.symm h).le.trans (span_le.mpr hn))

omit [NumberField K] in
lemma subbox (h : W ≤ V) : box W R ⊆ box V R :=
  fun _ hx => ⟨⟨h hx.1.1, hx.1.2⟩, hx.2⟩

omit [NumberField K] in
lemma full_of_span (s : Set (Vec K m)) (hs : s ⊆ box V R) : Full (span K s) R := by
  refine le_antisymm (span_le_box _ _) (span_mono ?_)
  intro x hx
  exact ⟨⟨subset_span hx, (hs hx).1.2⟩, (hs hx).2⟩

lemma extend_full {W : Space K m} (h : Full V R) (hw : W ≤ V) (hwf : Full W R)
    (hlo : finrank K W ≤ k) (hhi : k ≤ finrank K V) :
    ∃ P : Space K m, W ≤ P ∧ P ≤ V ∧ Full P R ∧ finrank K P = k := by
  by_cases he : finrank K W = k
  · exact ⟨W,le_rfl,hw,hwf,he⟩
  obtain ⟨x,hx,hout⟩ := outside h (W := W) (fun hv => he (le_antisymm hlo (hhi.trans (finrank_mono hv))))
  let D := W ⊔ K ∙ x
  have hd : finrank K D = finrank K W + 1 := finrank_sup_span_singleton hout
  have hdf : Full D R := by
    have e : D = span K (insert x (box W R)) := by
      rw [span_insert, show span K _ = W from hwf, sup_comm]
    rw [e]
    exact full_of_span _ (Set.insert_subset hx (subbox hw))
  obtain ⟨P,hp,hpv,hf,hk⟩ := extend_full h (show D ≤ V from
    sup_le hw (span_le.mpr (Set.singleton_subset_iff.mpr hx.1.1))) hdf (by omega) hhi
  exact ⟨P, le_sup_left.trans hp, hpv, hf,hk⟩
termination_by k - finrank K W
decreasing_by rw [finrank_sup_span_singleton hout]; omega

lemma parent (hr : 1 ≤ R) (hv : V ∈ fresh K m (k+1) R) :
    ∃ W ∈ spaces K m k R, W ≤ V ∧ box V (R/2) ⊆ box W (R/2) := by
  obtain ⟨hd,hf,hn⟩ := mem_fresh.mp hv
  let A := span K (box V (R/2))
  have ha : A ≤ V := span_le_box _ _
  have hal : finrank K A < finrank K V := finrank_lt_finrank_of_lt (lt_of_le_of_ne ha hn)
  obtain ⟨W,hw,hwv,hwf,hk⟩ := extend_full (k := k) hf ha
    (full_of_span _ (box_mono (by linarith))) (by omega) (by omega)
  exact ⟨W, mem_spaces.mpr ⟨hk,hwf⟩,hwv,
    fun x hx => ⟨⟨hw (subset_span hx), hx.1.2⟩, hx.2⟩⟩

lemma extension_count (s : Finset (Space K m)) (hr : 1 ≤ R) (hw : finrank K W = k)
    (hs : ∀ V ∈ s, V ∈ fresh K m (k+1) R ∧ W ≤ V) :
    s.card * cnt W R ≤ 16 ^ (deg K*m) * R ^ (deg K*m) := by
  have ht (V : s) := hs V V.property
  have he (V : s) : ∃ x ∈ box V.val R, x ∉ W := by
    obtain ⟨hd,hf,-⟩ := mem_fresh.mp (ht V).1
    exact outside hf fun h => by have := finrank_mono h; omega
  choose x hx ho using he
  let f (a : s × box W R) := x a.1 + a.2.val
  have hb (a) : f a ∈ box (⊤ : Space K m) (2*R) := by
    rw [two_mul]
    exact box_add (subbox le_top (hx _)) (subbox le_top a.2.property)
  have key (a) : W ⊔ K ∙ f a = a.1.val := by
    have hne : f a ∉ W := fun h => ho _ ((W.add_mem_iff_left a.2.property.1.1).mp h)
    have hf : f a ∈ a.1.val := a.1.val.add_mem (hx _).1.1 ((ht _).2 a.2.property.1.1)
    apply eq_of_le_of_finrank_le (sup_le (ht _).2 (span_le.mpr (Set.singleton_subset_iff.mpr hf)))
    rw [finrank_sup_span_singleton hne, hw,(mem_fresh.mp (ht a.1).1).1]
  have hi : Function.Injective (fun a => (⟨f a,hb a⟩ : box (⊤ : Space K m) (2*R))) := by
    rintro ⟨v,a⟩ ⟨w,b⟩ h
    have heq : f (v,a) = f (w,b) := congrArg Subtype.val h
    have he' : v = w := Subtype.ext ((key (v,a)).symm.trans (by rw [heq,key]))
    subst w
    exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))
  have : Finite (box (⊤ : Space K m) (2*R)) := box_fin _ _
  have hh := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hh
  refine le_trans ?_ (ambient K m hr)
  unfold cnt
  exact_mod_cast hh

def A (K : Type*) [Field K] [NumberField K] (m : ℕ) : ℝ := 4 ^ (deg K*m)
def D (K : Type*) [Field K] [NumberField K] (m : ℕ) : ℝ := 8 ^ (deg K*m)
lemma Ap (K : Type*) [Field K] [NumberField K] (m : ℕ) : 0 < A K m := by unfold A; positivity
lemma Dp (K : Type*) [Field K] [NumberField K] (m : ℕ) : 0 < D K m := by unfold D; positivity

lemma uniform (V : Space K m) (hr : 1 ≤ R) : Wt V R ≤ D K m := by
  have h : box V (1/2) = {0} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨box_zero _ (by norm_num), fun _ hx => tiny hx (by norm_num)⟩
  refine (growth V (show (0:ℝ) < 1/2 by norm_num) (by linarith : (1:ℝ)/2/2 ≤ R)).trans ?_
  unfold Wt cnt D
  rw [h, Set.ncard_singleton, Nat.cast_one, div_pow, one_pow, one_div, one_div, inv_inv,
    show (8:ℝ) = 4*2 by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (dim_ambient V))) (by positivity)

lemma relative (hr : 1 ≤ R) (hv : finrank K V = k+1) (hw : finrank K W = k)
    (hb : box V (R/2) ⊆ box W (R/2)) :
    Wt V R * R ^ deg K ≤ A K m * Wt W R := by
  have hp : 0 < R := by linarith
  have h := shrink V (q := 4) (by decide) hp.le (S := R/2) (by norm_num; linarith)
  have hc : cnt V R ≤ A K m * cnt W R := by
    norm_num at h
    refine h.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left _ (dim_ambient V))) ?_ (cnt_nn _ _) (Ap _ _).le)
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (hb.trans (box_mono (by linarith))) (box_fin _ _))
  unfold Wt
  rw [hv, hw, Nat.mul_succ, pow_add, ← mul_div_assoc]
  field_simp
  exact hc

def L (K : Type*) [Field K] [NumberField K] (m n s : ℕ) : ℝ := A K m ^ n * D K m ^ s

lemma lp (K : Type*) [Field K] [NumberField K] (m n s : ℕ) : 0 < L K m n s :=
  mul_pos (pow_pos (Ap _ _) _) (pow_pos (Dp _ _) _)

lemma step_wt {a s : ℕ} (ha : a ≤ 1) (hn : n = m+s+a)
    (hr : 1 ≤ R) (hv : finrank K V = k+1) (hw : finrank K W = k)
    (hb : box V (R/2) ⊆ box W (R/2)) :
    R ^ (deg K*m) * (R ^ (deg K*(s+a+k*a)) * Wt V R ^ n) ≤
      cnt W R * (L K m n s * Wt W R ^ m) := by
  have hp : 0 < R := by linarith
  have h := pow_le_pow_left₀ (mul_nonneg (wt_nn V hp) (pow_nonneg hp.le _)) (relative hr hv hw hb) n
  have hh : Wt W R ^ a * (R ^ (deg K*k))^a ≤ cnt W R := by
    rw [← mul_pow]
    have eq : Wt W R * R ^ (deg K*k) = cnt W R := by
      unfold Wt
      rw [hw,div_mul_cancel₀ _ (by positivity)]
    rw [eq]
    exact (pow_le_pow_right₀ (cnt_one W hp.le) ha).trans_eq (pow_one _)
  have ht := wt_nn W hp
  have h' := mul_le_mul (pow_le_pow_left₀ ht (uniform W hr) s) hh
    (by positivity) (pow_pos (Dp _ _) _).le
  calc
    _ = (Wt V R * R ^ deg K) ^ n * (R ^ (deg K*k))^a := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      rw [mul_comm (Wt V R ^ n), mul_right_comm, ← pow_add]
      rw [hn]; ring_nf
    _ ≤ (A K m * Wt W R) ^ n * (R ^ (deg K*k))^a :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (A K m ^ n * Wt W R ^ m) *
        (Wt W R ^ s * (Wt W R ^ a * (R ^ (deg K*k))^a)) := by
      rw [hn,mul_pow,pow_add (Wt W R),pow_add (Wt W R)]; ring
    _ ≤ (A K m ^ n * Wt W R ^ m) * (D K m ^ s * cnt W R) :=
      mul_le_mul_of_nonneg_left h' (mul_nonneg (pow_pos (Ap _ _) _).le (by positivity))
    _ = _ := by unfold L; ring

def M (K : Type*) [Field K] [NumberField K] (m n s : ℕ) : ℝ :=
  16 ^ (deg K*m) * L K m n s
lemma mp (K : Type*) [Field K] [NumberField K] (m n s : ℕ) : 0 < M K m n s :=
  mul_pos (by positivity) (lp _ _ _ _)

lemma step_sum (K : Type*) [Field K] [NumberField K] {m n a s : ℕ} (ha : a ≤ 1) (hn : n = m+s+a)
    (k : ℕ) (hr : 1 ≤ R) :
    R ^ (deg K*(s+a+k*a)) * (∑ V ∈ fresh K m (k+1) R, Wt V R ^ n) ≤
      M K m n s * ∑ W ∈ spaces K m k R, Wt W R ^ m := by
  let b := fresh K m (k+1) R
  choose! f hf hg hh using fun V (hv : V ∈ b) => parent hr hv
  have hp : 0 < R := by linarith
  rw [← Finset.sum_fiberwise_of_maps_to hf, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun W hw => ?_
  let u := b.filter (fun V => f V = W)
  have h (V) (hv : V ∈ u) : V ∈ b ∧ f V = W := Finset.mem_filter.mp hv
  have hw' := (mem_spaces.mp hw).1
  have hc := extension_count u hr hw' (fun V hv =>
    ⟨(h V hv).1, (h V hv).2 ▸ hg V (h V hv).1⟩)
  apply le_of_mul_le_mul_left _ (pow_pos hp (deg K*m))
  rw [Finset.mul_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _V ∈ u, cnt W R * (L K m n s * Wt W R ^ m) := by
      refine Finset.sum_le_sum fun V hv => step_wt ha hn hr (mem_fresh.mp (h V hv).1).1 hw' ?_
      rw [← (h V hv).2]
      exact hh V (h V hv).1
    _ = (u.card * cnt W R) * (L K m n s * Wt W R ^ m) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ (16 ^ (deg K*m) * R ^ (deg K*m)) * (L K m n s * Wt W R ^ m) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (lp _ _ _ _).le (pow_nonneg (wt_nn _ hp) _))
    _ = _ := by unfold M; ring

def r (t : ℕ) : ℝ := 2 ^ t
lemma r1 (t : ℕ) : 1 ≤ r t := one_le_pow₀ (by norm_num)
lemma rp (t : ℕ) : 0 < r t := zero_lt_one.trans_le (r1 _)
lemma rmono {i j : ℕ} (h : i ≤ j) : r i ≤ r j := pow_le_pow_right₀ (by norm_num) h

lemma spaces_mono (K : Type*) [Field K] [NumberField K] (m k : ℕ) (h : R ≤ T) :
    spaces K m k R ⊆ spaces K m k T := by
  intro V hv
  obtain ⟨hd,hf⟩ := mem_spaces.mp hv
  exact mem_spaces.mpr ⟨hd,hf.mono h⟩

lemma decompose (hk : 0 < k) (t : ℕ) (f : Space K m → ℝ) :
    ∑ V ∈ spaces K m k (r t), f V =
      ∑ i ∈ Finset.range (t+1), ∑ V ∈ fresh K m k (r i), f V := by
  induction t with
  | zero =>
    have e : spaces K m k (r 0 / 2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro V hv
      obtain ⟨hd,hf⟩ := mem_spaces.mp hv
      have he : V = ⊥ := by
        refine le_bot_iff.mp (le_trans (ge_of_eq hf) (span_le.mpr ?_))
        exact fun _ hx => tiny hx (by norm_num [r])
      rw [he, finrank_bot] at hd
      omega
    simp [fresh,e]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, add_comm (∑ V ∈ spaces K m k (r t), f V), fresh,
      show r (t+1)/2 = r t by unfold r; rw [pow_succ]; ring]
    exact (Finset.sum_sdiff (spaces_mono K m k (rmono (Nat.le_succ t)))).symm

lemma zero_bound (K : Type*) [Field K] [NumberField K] (m : ℕ) (hr : 1 ≤ R) :
    (∑ W ∈ spaces K m 0 R, Wt W R ^ m) ≤ D K m ^ m := by
  have h : spaces K m 0 R ⊆ {⊥} := by
    intro V hv
    exact Finset.mem_singleton.mpr (finrank_eq_zero.mp (mem_spaces.mp hv).1)
  have hp : 0 < R := by linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => pow_nonneg (wt_nn _ hp) _)).trans ?_
  rw [Finset.sum_singleton]
  exact pow_le_pow_left₀ (wt_nn _ hp) (uniform _ hr) _

lemma mass_m (K : Type*) [Field K] [NumberField K] (m k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, (∑ V ∈ spaces K m k (r t), Wt V (r t) ^ m) ≤ C * (3/2)^t := by
  induction k with
  | zero =>
    refine ⟨_,pow_pos (Dp K m) m, fun t => (zero_bound K m (r1 t)).trans ?_⟩
    exact le_mul_of_one_le_right (pow_pos (Dp _ _) _).le (one_le_pow₀ (by norm_num))
  | succ k ih =>
    obtain ⟨C,hc,h⟩ := ih
    let B := A K m ^ m * (M K m m 0 * C)
    have hB : 0 < B := mul_pos (pow_pos (Ap _ _) _) (mul_pos (mp _ _ _ _) hc)
    refine ⟨B*3,by positivity,fun t => ?_⟩
    rw [decompose (by omega)]
    calc
      _ ≤ ∑ i ∈ Finset.range (t+1), B * (3/2)^i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hit : r i ≤ r t := rmono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        have hi' := rp i
        have hh := step_sum K (a := 0) (s := 0) (n := m) (m := m) (by decide) rfl k (r1 i)
        simp only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul] at hh
        calc
          _ ≤ ∑ V ∈ fresh K m (k+1) (r i), (A K m * Wt V (r i)) ^ m := by
            exact Finset.sum_le_sum fun V _ => pow_le_pow_left₀ (wt_nn V (rp t))
              (growth V hi' (by linarith)) _
          _ = A K m ^ m * ∑ V ∈ fresh K m (k+1) (r i), Wt V (r i)^m := by
            simp only [mul_pow,Finset.mul_sum]
          _ ≤ A K m ^ m * (M K m m 0 * (C * (3/2)^i)) := by
            exact mul_le_mul_of_nonneg_left (hh.trans
              (mul_le_mul_of_nonneg_left (h i) (mp _ _ _ _).le)) (pow_pos (Ap _ _) _).le
          _ = _ := by unfold B; ring
      _ ≤ B * 3 * (3/2)^t := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (3:ℝ)/2 ≠ 1), pow_succ]
        norm_num; linarith

def special (K : Type*) [Field K] [NumberField K] (m n k : ℕ) : Prop :=
  deg K = 1 ∧ k = 1 ∧ m + 1 = n

def mass (K : Type*) [Field K] [NumberField K] (m n k i : ℕ) :=
  ∑ V ∈ fresh K m k (r i), Wt V (r i) ^ n

lemma rate (K : Type*) [Field K] [NumberField K] (hk : 0 < k) (hn : m < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, r i * mass K m n k i ≤
      C * (if special K m n k then 1 else (3/4)^i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let s := n - m - 1
  have hn' : n = m+s+1 := by omega
  have h (i : ℕ) := step_sum K (a := 1) (by decide) hn' k (r1 i)
  have hd : 0 < deg K := Module.finrank_pos
  by_cases hq : special K m n (k+1)
  · have ⟨hd',hk',hn''⟩ := hq
    have he : k = 0 := by omega
    have hs : s = 0 := by omega
    refine ⟨M K m n s * D K m ^ m, mul_pos (mp _ _ _ _) (pow_pos (Dp _ _) _),fun i => ?_⟩
    rw [if_pos hq,mul_one]
    have hi := h i
    rw [show deg K * (s+1+k*1) = 1 by rw [hd',hs,he], pow_one,he] at hi
    rw [he]
    exact hi.trans (mul_le_mul_of_nonneg_left (zero_bound K m (r1 i)) (mp _ _ _ _).le)
  obtain ⟨C,hc,hm⟩ := mass_m K m k
  refine ⟨M K m n s * C, mul_pos (mp _ _ _ _) hc,fun i => ?_⟩
  have he : 2 ≤ deg K * (s+1+k*1) := by
    unfold special at hq
    by_cases he : deg K = 1
    · rw [he,one_mul]; omega
    exact le_trans (show 2 ≤ deg K by omega) (Nat.le_mul_of_pos_right _ (by omega))
  rw [if_neg hq]
  have hp := rp i
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← sq]
  calc
    _ ≤ r i ^ (deg K*(s+1+k*1)) * mass K m n (k+1) i := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (r1 i) he)
        (Finset.sum_nonneg fun _ _ => pow_nonneg (wt_nn _ hp) _)
    _ ≤ M K m n s * (C * (3/2)^i) :=
      (h i).trans (mul_le_mul_of_nonneg_left (hm i) (mp _ _ _ _).le)
    _ = _ := by
      rw [show (3:ℝ)/2 = 2*(3/4) by norm_num,mul_pow]
      unfold r; ring

def bad (V : Space K m) (n : ℕ) (T : ℝ) := balls V n T \ good V n T
lemma bad_ne (a : bad V n T) : cs a.val ≠ V := fun he => a.property.2 ⟨a.property.1,he⟩
lemma bad_le (a : bad V n T) : cs a.val ≤ V := by
  refine span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact (a.property.1.1 j).1

def rest (a : Cols K m n) (j : Fin n) := span K (a '' (Set.univ \ {j}))
lemma redundant (a : bad V n T) (hn : m < n) : ∃ j, a.val j ∈ rest a.val j := by
  by_contra! h
  have hi : LinearIndependent K a.val := linearIndependent_iff_notMem_span.mpr h
  have hh := hi.fintype_card_le_finrank
  simp [Vec] at hh
  omega

omit [NumberField K] in
lemma rest_eq {a : Cols K m n} {j} (hj : a j ∈ rest a j) : cs a = rest a j := by
  refine le_antisymm (span_le.mpr ?_) (span_mono (Set.image_subset_range _ _))
  rintro _ ⟨i,rfl⟩
  by_cases hi : i = j
  · rw [hi]; exact hj
  exact subset_span ⟨i,⟨Set.mem_univ _,hi⟩,rfl⟩

lemma bad_inj (h : Full V R) (hn : m < n) (hr : 0 < R) (ht : 0 < T) :
    ((bad V n T).ncard : ℝ) * (T/R) ≤ n * cnt V (2*T) ^ n := by
  let q := ⌈T/R⌉₊
  choose! x hx ho using fun W (hh : ¬ V ≤ W) => outside h hh
  choose j hj using fun a : bad V n T => redundant a hn
  have ha (a : bad V n T) : ¬ V ≤ cs a.val := fun hh => bad_ne a (le_antisymm (bad_le a) hh)
  let f (a : bad V n T) (u : Fin q) (i : Fin n) :=
    if i = j a then a.val i + u.val • x (cs a.val) else a.val i
  have hb (a : bad V n T) (u : Fin q) (i) : f a u i ∈ box V (2*T) := by
    have hc := cols_box a.property.1 i
    unfold f
    split
    · rw [two_mul]
      refine box_add hc ⟨(lat V).smul_of_tower_mem _ (hx _ (ha a)).1, ?_⟩
      intro l σ
      have hu : (u.val : ℝ) < T/R := Nat.lt_ceil.mp u.isLt
      rw [scale_small]
      exact (mul_le_mul_of_nonneg_left ((hx _ (ha a)).2 l σ) (Nat.cast_nonneg _)).trans
        ((lt_div_iff₀ hr).mp hu).le
    exact box_mono (by linarith) hc
  let g (p : bad V n T × Fin q) := (j p.1,fun i => (⟨f p.1 p.2 i,hb _ _ i⟩ : box V (2*T)))
  have hi : Function.Injective g := by
    rintro ⟨a,u⟩ ⟨b,v⟩ e
    have ej : j a = j b := congrArg Prod.fst e
    have ef (i) : f a u i = f b v i := congrArg (fun p => (p.2 i : box V (2*T)).val) e
    have eo (i) (hij : i ≠ j a) : a.val i = b.val i := by
      simpa only [f,← ej,if_neg hij] using ef i
    have es : cs a.val = cs b.val := by
      rw [rest_eq (hj a),rest_eq (hj b),← ej]
      exact congrArg (span K) (Set.image_congr fun i hi => eo i hi.2)
    have ee := ef (j a)
    simp only [f, ← ej, if_true, ← es] at ee
    have eu : u = v := by
      by_contra huv
      have hz : (u.val : K) - v.val ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (fun h => huv (Fin.ext h) : u.val ≠ v.val))
      apply ho _ (ha a)
      apply ((cs a.val).smul_mem_iff hz).mp
      rw [sub_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
        show u.val • x (cs a.val) - v.val • x (cs a.val) = b.val (j a) - a.val (j a) by
          rw [sub_eq_sub_iff_add_eq_add]; rw [add_comm _ (a.val _),ee]]
      exact (cs a.val).sub_mem (by rw [es]; exact subset_span (Set.mem_range_self _))
        (subset_span (Set.mem_range_self _))
    subst v
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
    by_cases hi : i = j a
    · subst i; exact add_right_cancel ee
    exact eo _ hi
  have : Finite (box V (2*T)) := box_fin _ _
  have hh := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_coe_set_eq,
    Nat.card_coe_set_eq] at hh
  refine (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans ?_
  unfold cnt
  exact_mod_cast hh

def P (V : Space K m) (n : ℕ) := deg K * finrank K V * n
def J (K : Type*) [Field K] [NumberField K] (m n : ℕ) : ℝ :=
  n * (A K m ^ n * 2 ^ (deg K*m*n))

lemma norm_bound (V : Space K m) (n : ℕ) (hr : 0 < R) (ht : R/2 ≤ T) :
    cnt V T ^ n / T ^ P V n ≤ A K m ^ n * Wt V R ^ n := by
  unfold P
  rw [pow_mul,← div_pow,← mul_pow]
  exact pow_le_pow_left₀ (wt_nn V (by linarith : 0 < T)) (growth _ hr ht) _

lemma bad_rate (h : Full V R) (hn : m < n) (hr : 0 < R) (ht : R/2 ≤ T) :
    T * ((F V n T - G V n T) / T ^ P V n) ≤ J K m n * (R * Wt V R ^ n) := by
  have ht' : 0 < T := by linarith
  have he : F V n T - G V n T = ((bad V n T).ncard : ℝ) := by
    have hs : good V n T ⊆ balls V n T := fun _ ha => ha.1
    unfold bad F G
    rw [Set.ncard_sdiff hs (good_fin _ _ _),Nat.cast_sub (Set.ncard_le_ncard hs (balls_fin _ _ _))]
  rw [he]
  have hu := norm_bound V n hr (by linarith : R/2 ≤ 2*T)
  have hp : P V n ≤ deg K*m*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dim_ambient V))
  have hw := wt_nn V hr
  have ha := Ap K m
  calc
    _ = R * ((((bad V n T).ncard : ℝ) * (T/R)) / T ^ P V n) := by field_simp
    _ ≤ R * ((n * cnt V (2*T) ^ n) / T ^ P V n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (bad_inj h hn hr ht') (by positivity)) hr.le
    _ = R * (n * ((cnt V (2*T) ^ n / (2*T) ^ P V n) * 2 ^ P V n)) := by
      rw [mul_pow]; field_simp
    _ ≤ R * (n * ((A K m ^ n * Wt V R ^ n) * 2 ^ (deg K*m*n))) := by
      gcongr; norm_num
    _ = _ := by unfold J; ring

lemma Fnn (V : Space K m) (n : ℕ) (T : ℝ) : 0 ≤ F V n T := Nat.cast_nonneg _
lemma Gnn (V : Space K m) (n : ℕ) (T : ℝ) : 0 ≤ G V n T := Nat.cast_nonneg _

lemma lift_upper (h : Full V R) (hr : 0 < R) {q : ℕ} (hq : 0 < q)
    (hTU : U ≤ q * (T - E K m n * R)) :
    F V n U ≤ (q : ℝ) ^ P V n * F V n T := by
  obtain ⟨e,he⟩ := digit_lift h hr n hq
  let d (a : balls V n U) (j) := res V q ⟨a.val j,a.property.1 j⟩
  have hz (a : balls V n U) : ∃ b : balls V n T, q • b.val = a.val - e (d a) := by
    obtain ⟨⟨hx,hx'⟩,hb⟩ := he (d a)
    choose z hz using fun j => (res_eq (V := V) (q := q)
      ⟨a.val j,a.property.1 j⟩ ⟨e (d a) j,hx j⟩).mp (hx' j).symm
    have ee : q • (fun j => (z j).val) = a.val - e (d a) := funext hz
    refine ⟨⟨_,fun j => (z j).property,?_⟩,ee⟩
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hq : (0:ℝ) < q)
    rw [← arch_nsmul,ee,arch_sub]
    refine (norm_sub_le _ _).trans ((add_le_add a.property.2 hb).trans ?_)
    rw [mul_sub] at hTU
    exact le_sub_iff_add_le.mp hTU
  choose b hb using hz
  have hi : Function.Injective (fun a : balls V n U => ((d a : Digit V n q), b a)) := by
    intro a c heq
    obtain ⟨hd,hb'⟩ := Prod.mk.inj heq
    have hh := hb a
    rw [hb',hd,hb] at hh
    exact Subtype.ext (sub_left_inj.mp hh.symm)
  have := modfin V hq
  have : Finite (balls V n T) := balls_fin _ _ _
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,digit_card h hr,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at hc
  unfold F P
  exact_mod_cast hc

lemma Ep (K : Type*) [Field K] [NumberField K] (m n : ℕ) : 0 < E K m n :=
  zero_lt_one.trans_le (Eone _ _ _)

lemma compare_F (h : Full V R) (hr : 0 < R) (hs : 0 ≤ S)
    (ht : E K m n * R < T) :
    F V n S / (S + E K m n * R) ^ P V n ≤ F V n T / (T - E K m n * R) ^ P V n := by
  let a := S + E K m n * R
  let b := T - E K m n * R
  let p := P V n
  have ha : 0 < a := add_pos_of_nonneg_of_pos hs (mul_pos (Ep _ _ _) hr)
  have hb : 0 < b := sub_pos.mpr ht
  change F V n S / a ^ p ≤ F V n T / b ^ p
  rw [div_le_div_iff₀ (pow_pos ha _) (pow_pos hb _),← le_div_iff₀ (pow_pos hb _),
    mul_div_assoc,← div_pow,mul_comm (F V n T)]
  have lim : Tendsto (fun l : ℕ => (a/b + 1/(l:ℝ))^p * F V n T) atTop
      (𝓝 ((a/b)^p * F V n T)) := by
    have h0 : Tendsto (fun l : ℕ => 1/(l:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (((h0.const_add (a/b)).pow p).mul_const (F V n T))
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with l hl
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  let q := ⌈l*a/b⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hlq : (l:ℝ)*a ≤ q*b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hh : (l:ℝ)^p * F V n S ≤ (q:ℝ)^p * F V n T :=
    (lift_lower h hr hl (U := l*a) le_rfl).trans (lift_upper h hr hq hlq)
  have hq' : (q:ℝ)/l ≤ a/b + 1/l := by
    rw [div_le_iff₀ hl']
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (l:ℝ)*a/b)).le.trans_eq ?_
    field_simp
  calc
    _ ≤ ((q:ℝ)/l)^p * F V n T := by
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact hh
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq' _) (Fnn _ _ _)

def values (V : Space K m) (n : ℕ) (R : ℝ) : Set ℝ :=
  (fun T => F V n T / (T + E K m n * R) ^ P V n) '' Set.Ici (0:ℝ)
def coeff (V : Space K m) (n : ℕ) (R : ℝ) : ℝ := sSup (values V n R)

lemma value_mem (V : Space K m) (n : ℕ) (R : ℝ) (ht : 0 ≤ T) :
    F V n T / (T + E K m n * R) ^ P V n ∈ values V n R := ⟨T,ht,rfl⟩

lemma coeff_upper (h : Full V R) (hr : 0 < R) (ht : E K m n * R < T) :
    coeff V n R ≤ F V n T / (T - E K m n * R) ^ P V n := by
  refine csSup_le ⟨_,value_mem V n R le_rfl⟩ ?_
  rintro _ ⟨S,hs,rfl⟩
  exact compare_F h hr hs ht

lemma coeff_lower (h : Full V R) (hr : 0 < R) (ht : 0 ≤ T) (n : ℕ) :
    F V n T / (T + E K m n * R) ^ P V n ≤ coeff V n R := by
  refine le_csSup ?_ (value_mem V n R ht)
  refine ⟨F V n (E K m n * R + 1) / (E K m n * R + 1 - E K m n * R) ^ P V n, ?_⟩
  rintro _ ⟨S,hs,rfl⟩
  exact compare_F h hr hs (lt_add_one _)

lemma coeff_nn (h : Full V R) (hr : 0 < R) (n : ℕ) : 0 ≤ coeff V n R :=
  (div_nonneg (Fnn _ _ _) (pow_nonneg (add_nonneg le_rfl (mul_pos (Ep _ _ _) hr).le) _)).trans
    (coeff_lower h hr le_rfl n)

def B (K : Type*) [Field K] [NumberField K] (m n : ℕ) : ℝ :=
  A K m ^ n * (1 + E K m n) ^ (deg K*m*n)
lemma Bp (K : Type*) [Field K] [NumberField K] (m n : ℕ) : 0 < B K m n :=
  mul_pos (pow_pos (Ap _ _) _) (pow_pos (add_pos zero_lt_one (Ep _ _ _)) _)

lemma coeff_bound (h : Full V R) (hr : 0 < R) (n : ℕ) :
    coeff V n R ≤ B K m n * Wt V R ^ n := by
  let b := 1 + E K m n
  have he := Ep K m n
  have hb : 1 ≤ b := le_add_of_nonneg_right he.le
  have ht : E K m n * R < b * R := mul_lt_mul_of_pos_right (lt_add_of_pos_left _ zero_lt_one) hr
  have hp : P V n ≤ deg K*m*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dim_ambient V))
  have hw := wt_nn V hr
  have ha := Ap K m
  refine (coeff_upper h hr ht).trans ?_
  rw [show b * R - E K m n * R = R by unfold b; ring]
  calc
    _ ≤ cnt V (b*R)^n / R^P V n := div_le_div_of_nonneg_right (F_bound _ _ _) (by positivity)
    _ = (cnt V (b*R)^n / (b*R)^P V n) * b^P V n := by
      have : 0 < b := by linarith
      rw [mul_pow]; field_simp
    _ ≤ (A K m ^ n * Wt V R ^ n) * b^(deg K*m*n) :=
      mul_le_mul (norm_bound _ _ hr (by nlinarith)) (pow_le_pow_right₀ hb hp)
        (pow_nonneg (by linarith) _) (by positivity)
    _ = _ := by unfold B b; ring

def Z (d : ℕ) (b : ℝ) := 1 + d * (1 + b)^d

lemma smooth {x c u b : ℝ} {p d : ℕ} (hp : p ≤ d) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hb : u ≤ b)
    (h₁ : x ≤ c * (1 + u)^p) (h₂ : u < 1 → c * (1 - u)^p ≤ x) :
    |x - c| ≤ c * (u * Z d b) := by
  have hb' := hu.trans hb
  have he (y : ℝ) (hy : |y - 1| ≤ u) : |y^p - 1| ≤ u * Z d b := by
    have hm : max |y| |(1:ℝ)| ≤ 1+b := by
      rw [abs_one,max_le_iff,abs_le]
      rw [abs_le] at hy
      constructor
      · constructor <;> linarith
      · linarith
    have hh := abs_pow_sub_pow_le y 1 p
    rw [one_pow] at hh
    apply hh.trans
    calc
      _ ≤ u * d * (1+b)^d := by
        gcongr
        exact (pow_le_pow_left₀ (le_max_of_le_right (abs_nonneg _)) hm _).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      _ ≤ _ := by unfold Z; linarith
  rw [abs_le]
  constructor
  · by_cases h : u < 1
    · have hh := (abs_le.mp (he (1-u) (by simp [abs_of_nonneg hu]))).1
      have := mul_le_mul_of_nonneg_left hh hc
      linarith [h₂ h]
    have hz : 1 ≤ Z d b := le_add_of_nonneg_right (by positivity)
    have hh := le_mul_of_one_le_right hc (one_le_mul_of_one_le_of_one_le (le_of_not_gt h) hz)
    linarith
  · have hh := (abs_le.mp (he (1+u) (by simp [abs_of_nonneg hu]))).2
    have := mul_le_mul_of_nonneg_left hh hc
    linarith

def err (K : Type*) [Field K] [NumberField K] (m n : ℕ) : ℝ :=
  B K m n * E K m n * Z (deg K*m*n) (2*E K m n) + J K m n

lemma err_nn (K : Type*) [Field K] [NumberField K] (m n : ℕ) : 0 ≤ err K m n := by
  have := Ep K m n
  have := Ap K m
  have := Bp K m n
  unfold err Z J
  positivity

lemma local_rate (h : Full V R) (hn : m < n) (hr : 0 < R) (ht : R/2 ≤ T) :
    T * |G V n T / T ^ P V n - coeff V n R| ≤ err K m n * (R * Wt V R ^ n) := by
  let p := P V n
  let c := coeff V n R
  let u := E K m n * R / T
  let z := Z (deg K*m*n) (2 * E K m n)
  have ht' : 0 < T := by linarith
  have he := Ep K m n
  have hu : 0 < u := by unfold u; positivity
  have hz : 0 < z := by unfold z Z; positivity
  have hp : p ≤ deg K*m*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dim_ambient V))
  have hub : u ≤ 2 * E K m n := (div_le_iff₀ ht').mpr (by nlinarith)
  have hs : |F V n T / T ^ p - c| ≤ c * (u * z) := by
    refine smooth hp (coeff_nn h hr n) (div_nonneg (Fnn _ _ _) (by positivity)) hu.le hub ?_ ?_
    · rw [show 1 + u = (T + E K m n * R)/T by unfold u; field_simp,
        div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mp
        (coeff_lower h hr ht'.le n)) (by positivity)
    intro hu'
    have hlt : E K m n * R < T := by simpa using (div_lt_iff₀ ht').mp hu'
    rw [show 1 - u = (T - E K m n * R)/T by unfold u; field_simp,
      div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos (sub_pos.mpr hlt) _)).mp
      (coeff_upper h hr hlt)) (by positivity)
  have hb := bad_rate h hn hr ht
  have hh := abs_sub_le (G V n T/T^p) (F V n T/T^p) c
  rw [abs_sub_comm (G V n T / T^p) (F V n T / T^p),← sub_div,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr (G_le _ _ _)) (pow_nonneg ht'.le _))] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (add_le_add le_rfl (hs.trans (mul_le_mul_of_nonneg_right (coeff_bound h hr n)
      (mul_pos hu hz).le)))) ht'.le).trans ?_
  rw [mul_add]
  refine (add_le_add hb le_rfl).trans_eq ?_
  unfold err
  change _ + T * (_ * (E K m n * R / T * z)) = (_ * z + _) * _
  field_simp
  ring

open OMA.S_mo_454096

def cols (a : Matrix (Fin m) (Fin n) (𝓞 K)) : Cols K m n := fun j i => a i j

omit [NumberField K] in
lemma cols_ext {a b : Matrix (Fin m) (Fin n) (𝓞 K)} (he : cols a = cols b) : a = b :=
  Matrix.ext fun i j => RingOfIntegers.ext (congrFun (congrFun he j) i)

omit [NumberField K] in
lemma rank_cols (a : Matrix (Fin m) (Fin n) (𝓞 K)) :
    (a.map (fun entry => (entry : K))).rank = finrank K (cs (cols a)) :=
  Matrix.rank_eq_finrank_span_cols _

lemma arch_cols (a : Matrix (Fin m) (Fin n) (𝓞 K)) :
    archimedeanNorm a = ‖arch (cols a)‖ := by
  unfold archimedeanNorm
  rw [Subsingleton.elim (Fintype.ofFinite (K →+* ℂ)) (Embeddings.instFintypeRingHom K ℂ),
    EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [Fintype.sum_prod_type]; rfl

lemma partition (K : Type*) [Field K] [NumberField K] (m n k : ℕ) (hT : T ≤ R) :
    ((countedMatrices K m n k T).ncard : ℝ) =
      ∑ V ∈ spaces K m k R, G V n T := by
  let S := spaces K m k R
  let X := Σ v : S, good v.val n T
  let a (x : X) : Matrix (Fin m) (Fin n) (𝓞 K) :=
    Matrix.of fun i j => ⟨x.2.val j i, (x.2.property.1.1 j).2 i⟩
  have ac (x : X) : cols (a x) = x.2.val := rfl
  have ha (x : X) : a x ∈ countedMatrices K m n k T := by
    constructor
    · rw [rank_cols, ac,x.2.property.2]
      exact (mem_spaces.mp x.1.property).1
    rw [arch_cols,ac]
    exact x.2.property.1.2
  let f (x : X) : countedMatrices K m n k T := ⟨a x, ha x⟩
  have hi : Function.Injective f := by
    rintro ⟨v,x⟩ ⟨w,y⟩ h
    have ee : x.val = y.val := congrArg (fun z : countedMatrices K m n k T => cols z.val) h
    have ev : v = w := Subtype.ext (x.property.2.symm.trans (by rw [ee,y.property.2]))
    subst w
    have : x = y := Subtype.ext ee
    subst y
    rfl
  have hs : Function.Surjective f := by
    rintro ⟨b,hk,hb⟩
    rw [rank_cols] at hk
    rw [arch_cols] at hb
    have hg : cols b ∈ good (cs (cols b)) n T :=
      ⟨⟨fun j => ⟨subset_span (Set.mem_range_self _),fun i => (b i j).property⟩,hb⟩,rfl⟩
    have hv := mem_spaces.mpr ⟨hk,(full_good hg).mono hT⟩
    exact ⟨⟨⟨_,hv⟩,⟨_,hg⟩⟩,Subtype.ext (cols_ext rfl)⟩
  have : ∀ v : S, Finite (good v.val n T) := fun v => good_fin _ _ _
  have hh := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  unfold X at hh
  rw [Nat.card_sigma,Nat.card_coe_set_eq] at hh
  rw [← hh,Nat.cast_sum,← Finset.sum_finset_coe (fun V : Space K m => G V n T) S]
  simp only [Nat.card_coe_set_eq, G]
  rfl

def layerG (K : Type*) [Field K] [NumberField K] (m n k i : ℕ) (T : ℝ) :=
  ∑ V ∈ fresh K m k (r i), G V n T / T ^ (k*n*deg K)

lemma partition_norm (K : Type*) [Field K] [NumberField K] (m n : ℕ) (hk : 0 < k)
    {t : ℕ} (hT : T ≤ r t) :
    ((countedMatrices K m n k T).ncard : ℝ) / T ^ (k*n*deg K) =
      ∑ i ∈ Finset.range (t+1), layerG K m n k i T := by
  rw [partition K m n k hT,Finset.sum_div,decompose hk]
  rfl

open OMA.S_mo_454096

def lc (K : Type*) [Field K] [NumberField K] (m n k i : ℕ) :=
  ∑ V ∈ fresh K m k (r i), coeff V n (r i)

lemma layer_err (K : Type*) [Field K] [NumberField K] (k i : ℕ) (hn : m < n) (ht : r i/2 ≤ T) :
    T * |layerG K m n k i T - lc K m n k i| ≤ err K m n * (r i * mass K m n k i) := by
  have h := rp i
  have ht' : 0 < T := by linarith
  unfold layerG lc mass
  rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht'.le).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun V hv => ?_
  obtain ⟨hd,hf,-⟩ := mem_fresh.mp hv
  rw [show k*n*deg K = P V n by unfold P; rw [hd]; ring]
  exact local_rate hf hn h ht

lemma layer_size (K : Type*) [Field K] [NumberField K] (m n k i : ℕ) :
    0 ≤ lc K m n k i ∧ lc K m n k i ≤ B K m n * mass K m n k i := by
  unfold lc mass
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_nonneg (fun _ hv => coeff_nn (mem_fresh.mp hv).2.1 (rp _) _),
    Finset.sum_le_sum fun _ hv => coeff_bound (mem_fresh.mp hv).2.1 (rp _) _⟩

lemma series_tail (f : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (h : ∀ i, 0 ≤ f i ∧ r i * f i ≤ D) :
    ∃ C : ℝ, ∀ t : ℕ, |(∑ i ∈ Finset.range (t+1), f i) - C| ≤ D / r t := by
  let s (t : ℕ) := ∑ i ∈ Finset.range (t+1), f i
  have e (t : ℕ) : s (t+1) = s t + f (t+1) := Finset.sum_range_succ _ _
  have hs : Monotone s := monotone_nat_of_le_succ fun t => by
    rw [e]; exact le_add_of_nonneg_right (h _).1
  have ha : Antitone (fun t => s t + D / r t) := by
    apply antitone_nat_of_succ_le
    intro t
    rw [e]
    have ht : f (t+1) ≤ D / r (t+1) := (le_div_iff₀ (rp _)).mpr (by
      rw [mul_comm]; exact (h _).2)
    have he : D / r (t+1) + D / r (t+1) = D / r t := by
      unfold r; rw [pow_succ]; field_simp; ring
    linarith
  have ub (t : ℕ) : s t + D / r t ∈ upperBounds (Set.range s) := by
    rintro _ ⟨i,rfl⟩
    rcases le_total i t with hi|hi
    · exact (hs hi).trans (le_add_of_nonneg_right (div_nonneg hD (rp _).le))
    exact (le_add_of_nonneg_right (div_nonneg hD (rp _).le)).trans (ha hi)
  refine ⟨sSup (Set.range s), fun t => ?_⟩
  change |s t - _| ≤ _
  have hl := le_csSup (show BddAbove (Set.range s) from ⟨_,ub 0⟩) (Set.mem_range_self t)
  have hu := csSup_le (Set.range_nonempty s) (ub t)
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

def decay (q : Prop) [Decidable q] (i : ℕ) : ℝ := if q then 1 else (3/4)^i

lemma decay_le (q : Prop) [Decidable q] (i : ℕ) : decay q i ≤ 1 := by
  unfold decay
  split
  · exact le_rfl
  exact pow_le_one₀ (by norm_num) (by norm_num)

def cLog : ℝ := 5 + 4 / Real.log 2
lemma sum_decay (q : Prop) [Decidable q] (t : ℕ) (ht : 2 ≤ T) (ht' : r t/2 ≤ T) :
    (∑ i ∈ Finset.range (t+1), decay q i) + 1 ≤ cLog * (if q then Real.log T else 1) := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ht0 : 0 < T := by linarith
  have htl := Real.log_le_log (by norm_num) ht
  by_cases h : q
  · simp only [decay,if_pos h,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
      Nat.cast_add,Nat.cast_one]
    have hh := Real.log_le_log (rp t) (show r t ≤ 2*T by linarith)
    unfold r at hh
    rw [Real.log_pow,Real.log_mul (by norm_num) ht0.ne'] at hh
    unfold cLog
    rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hl]
    nlinarith [mul_pos ht0 (show 0 < Real.log 2 from hl),mul_pos hl (hl.trans_le htl)]
  simp only [decay,if_neg h,mul_one]
  rw [geom_sum_eq (by norm_num : (3:ℝ)/4 ≠ 1)]
  unfold cLog
  have hh : 0 < (3/4:ℝ)^(t+1) := by positivity
  norm_num
  linarith [show 0 < 4 / Real.log 2 by positivity]

lemma total_estimate (K : Type*) [Field K] [NumberField K] (m n k : ℕ) (hk : 0 < k) (hn : m < n) :
    ∃ C b : ℝ, ∀ T : ℝ, 2 ≤ T →
      |((countedMatrices K m n k T).ncard : ℝ) / T ^ (k*n*deg K) - C| ≤
        b / T * (if special K m n k then Real.log T else 1) := by
  let q := special K m n k
  obtain ⟨c,hc,h⟩ := rate K hk hn
  let D := (err K m n + B K m n) * c
  have he := err_nn K m n
  have hb := Bp K m n
  have hD : 0 < D := by unfold D; positivity
  have h' (i : ℕ) : r i * mass K m n k i ≤ c * decay q i := h i
  have hM (i : ℕ) : 0 ≤ r i * mass K m n k i :=
    mul_nonneg (rp _).le (Finset.sum_nonneg (fun _ _ => pow_nonneg (wt_nn _ (rp i)) _))
  have hS (i : ℕ) : 0 ≤ lc K m n k i ∧ r i * lc K m n k i ≤ D := by
    obtain ⟨hl,hu⟩ := layer_size K m n k i
    refine ⟨hl,(mul_le_mul_of_nonneg_left hu (rp i).le).trans ?_⟩
    rw [mul_left_comm]
    exact mul_le_mul (le_add_of_nonneg_left he)
      ((h' i).trans (mul_le_of_le_one_right hc.le (decay_le _ _))) (hM _) (by positivity)
  obtain ⟨C,hC⟩ := series_tail _ D hD.le hS
  refine ⟨C,D*cLog,fun T ht => ?_⟩
  have ht' : 0 < T := by linarith
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (by linarith : 1 ≤ T) (by norm_num : (1:ℝ) < 2)
  let t := j+1
  have ht₁ : r t/2 ≤ T := by unfold t r; rw [pow_succ]; linarith
  have ht₂ : T ≤ r t := hj'.le
  have hL (i) (hi : i ∈ Finset.range (t+1)) :
      T * |layerG K m n k i T - lc K m n k i| ≤ D * decay q i := by
    have hir := rmono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    refine (layer_err K k i hn (by linarith : r i/2 ≤ T)).trans ?_
    unfold D
    rw [mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right hb.le) (h' i) (hM _) (by positivity)
  let s := ∑ i ∈ Finset.range (t+1), lc K m n k i
  have htail : T * |s - C| ≤ D := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ht₂ (abs_nonneg _)).trans ((le_div_iff₀ (rp _)).mp (hC t))
  rw [partition_norm K m n hk ht₂,div_mul_eq_mul_div,le_div_iff₀ ht',mul_comm _ T]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ s C) ht'.le).trans ?_
  rw [mul_add]
  calc
    _ ≤ (∑ i ∈ Finset.range (t+1), D * decay q i) + D := by
      refine add_le_add ?_ htail
      unfold s
      rw [← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht'.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hL
    _ = D * ((∑ i ∈ Finset.range (t+1), decay q i) + 1) := by
      rw [mul_add,mul_one,Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc D cLog]
      exact mul_le_mul_of_nonneg_left (sum_decay q t ht ht₁) hD.le

end Layers

theorem OMA.solution : type_of% @OMA.S_mo_454096.main := by
  apply OMA.S_mo_454096.of_eventual_estimate
  intro K _ _ m n k hk _ hn
  obtain ⟨C,B,h⟩ := Layers.total_estimate K m n k hk hn
  refine ⟨C,B, (eventually_ge_atTop (2:ℝ)).mono fun T hT => ?_⟩
  have hh := h T hT
  unfold Layers.special Layers.deg at hh
  dsimp only
  split_ifs at hh ⊢ <;> exact hh
