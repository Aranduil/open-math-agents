import OMAReductions.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Shared.Logs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Complex
public def logSpace : Submodule ℚ ℂ where
  carrier := {z | exp z ∈ qbar}
  zero_mem' := show exp 0 ∈ qbar by rw [exp_zero]; exact qbar.one_mem
  add_mem' {x y} hx hy :=
    show exp (x + y) ∈ qbar by rw [exp_add]; exact qbar.mul_mem hx hy
  smul_mem' r z hz := by
    change IsIntegral ℚ (exp (r • z))
    apply IsIntegral.of_pow r.den_pos
    rw [← exp_nat_mul, Rat.smul_def, ← mul_assoc,
      show (r.den : ℂ) * r = (r.num : ℂ) by exact_mod_cast r.den_mul_eq_num]
    rw [exp_int_mul]
    exact zpow_mem (show exp z ∈ qbar from hz) _
@[simp] theorem mem_logSpace (z : ℂ) : z ∈ logSpace ↔ exp z ∈ qbar := Iff.rfl
theorem two_pi_I_mem_logSpace : (2 * Real.pi * I : ℂ) ∈ logSpace := by simp
public def logField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | exp z ∈ qbar}
theorem mem_logField {z : ℂ} (h : exp z ∈ qbar) : z ∈ logField :=
  IntermediateField.subset_adjoin qbar _ h
theorem logField_le {F : IntermediateField qbar ℂ} :
    logField ≤ F ↔ ∀ ⦃z : ℂ⦄, exp z ∈ qbar → z ∈ F :=
  IntermediateField.adjoin_le_iff
end OAI.NumberTheory.Transcendence
end
end

-- Groups.Hodge.OpposedDefs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
public structure IsOpposed (W F G : ℤ → Submodule ℂ V) : Prop where
  monoW : Monotone W
  antiF : Antitone F
  antiG : Antitone G
  botW : ∃ n, W n = ⊥
  topW : ∃ n, W n = ⊤
  botF : ∃ p, F p = ⊥
  topF : ∃ p, F p = ⊤
  botG : ∃ q, G q = ⊥
  topG : ∃ q, G q = ⊤
  disjoint (n p q : ℤ) : p + q = n + 1 →
    (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)
  spanning (n p q : ℤ) : p + q = n + 1 →
    W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q)
variable (W F G : ℤ → Submodule ℂ V)
public def deligneTail (W G : ℤ → Submodule ℂ V) (n p : ℤ) : Submodule ℂ V :=
  ⨆ j ≤ n, W j ⊓ G (j - p + 1)
public def delignePiece (i : ℤ × ℤ) : Submodule ℂ V :=
  let n := i.1 + i.2
  (W n ⊓ F i.1) ⊓ ((W n ⊓ G i.2) ⊔ deligneTail W G n i.1)
public def deligneColumn (p : ℤ) : Submodule ℂ V :=
  ⨆ q : ℤ, delignePiece W F G (p,q)
lemma delignePiece_le_W (i : ℤ × ℤ) :
    delignePiece W F G i ≤ W (i.1 + i.2) :=
  le_trans inf_le_left inf_le_left
lemma delignePiece_le_F (i : ℤ × ℤ) :
    delignePiece W F G i ≤ F i.1 :=
  le_trans inf_le_left inf_le_right
lemma deligneColumn_le_F (p : ℤ) :
    deligneColumn W F G p ≤ F p :=
  iSup_le fun q => delignePiece_le_F W F G (p,q)
variable {W F G}
lemma IsOpposed.swap (h : IsOpposed W F G) : IsOpposed W G F where
  monoW := h.monoW
  antiF := h.antiG
  antiG := h.antiF
  botW := h.botW
  topW := h.topW
  botF := h.botG
  topF := h.topG
  botG := h.botF
  topG := h.topF
  disjoint n p q hpq := by
    rw [inf_comm]
    exact h.disjoint _ _ _ ((add_comm q p).trans hpq)
  spanning n p q hpq := by
    rw [sup_right_comm]
    exact h.spanning _ _ _ ((add_comm q p).trans hpq)
variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']
variable {W' F' G' : ℤ → Submodule ℂ V'}
variable {σ : ℂ →+* ℂ} [RingHomSurjective σ]
variable (f : V →ₛₗ[σ] V')
lemma map_deligneTail_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hG : ∀ q, (G q).map f ≤ G' q) (n p : ℤ) :
    (deligneTail W G n p).map f ≤ deligneTail W' G' n p := by
  simp only [deligneTail, Submodule.map_iSup]
  exact iSup₂_mono fun _ _ =>
    (Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _))
lemma map_delignePiece_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (i : ℤ × ℤ) :
    (delignePiece W F G i).map f ≤ delignePiece W' F' G' i := by
  simp only [delignePiece]
  refine (Submodule.map_inf_le f).trans (inf_le_inf
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hF _))) ?_)
  rw [Submodule.map_sup]
  exact sup_le_sup
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _)))
    (map_deligneTail_le f hW hG _ _)
lemma map_deligneColumn_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (p : ℤ) :
    (deligneColumn W F G p).map f ≤ deligneColumn W' F' G' p := by
  simp only [deligneColumn, Submodule.map_iSup]
  exact iSup_mono fun _ => map_delignePiece_le f hW hF hG _
end OAI.NumberTheory.Transcendence.Groups
end
end

-- PadicLogarithms.Kummer
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
variable (F L : Type*) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
theorem pow_factorial_fixed [CharZero L] (σ : Gal(L/ℚ)) (x : F) :
    (σ ^ (Module.finrank ℚ F).factorial) (algebraMap F L x) = algebraMap F L x := by
  classical
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let ρ : Gal(L/ℚ) →* Equiv.Perm (F →ₐ[ℚ] L) :=
    { toFun := AlgEquiv.arrowCongr 1
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  have h : ρ (σ ^ (Module.finrank ℚ F).factorial) = 1 := by
    rw [map_pow, ← AlgHom.card ℚ F L, ← Fintype.card_perm]
    apply pow_card_eq_one
  exact congrArg (fun f => f (IsScalarTower.toAlgHom ℚ F L) x) h
theorem cyclotomic {n c : ℕ} (hn : 0 < n) (hc : c.Coprime n) :
    ∃ σ : Gal(L/F), ∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ (Module.finrank ℚ F).factorial) := by
  have : CharZero L := Algebra.charZero_of_charZero F L
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ L := IsAlgClosure.ofAlgebraic ℚ F L
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have h : IsConjRoot ℚ (ζ ^ c) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
      Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime c hc) hn]
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  refine ⟨{ (σ ^ (Module.finrank ℚ F).factorial).toRingEquiv with
    commutes' := pow_factorial_fixed F L σ }, fun z hz => ?_⟩
  change (σ ^ (Module.finrank ℚ F).factorial) z = _
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  suffices ∀ d : ℕ, (σ ^ d) ζ = ζ ^ (c ^ d) from by
    rw [map_pow, this, pow_right_comm]
  intro d
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, pow_succ]
private lemma central_factor (d : ℕ) (hd : 0 < d) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → ∃ c r : ℕ, c.Coprime n ∧ c ^ d * r ≡ r + B [MOD n] := by
  obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 2 ^ d from
    Nat.le_self_pow hd.ne' _)
  obtain ⟨C, hC⟩ := Nat.exists_eq_add_of_le (show 3 ≤ 3 ^ d from
    Nat.le_self_pow hd.ne' _)
  refine ⟨(1+A)*(2+C), by positivity, fun n hn => ?_⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have co := hm.coprime_two_left.pow_left k
  obtain ⟨c, hc, hc'⟩ := Nat.chineseRemainder co 3 2
  obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder co (1+A) (2+C)
  refine ⟨c, r, ?_, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, ?_⟩⟩
  · apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hc.gcd_eq]
      exact Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
    · rw [Nat.Coprime, hc'.gcd_eq]
      exact hm.coprime_two_left
  · apply ((hc.pow d).mul hr).trans
    convert hr.symm.add_right ((1+A)*(2+C)) using 1
    rw [hC]; ring
  · apply ((hc'.pow d).mul hr').trans
    convert hr'.symm.add_right ((1+A)*(2+C)) using 1
    rw [hA]; ring
private lemma descend_power :
    ∃ B > 0, ∀ (n : ℕ), 0 < n → ∀ (y : L) (a : F), y ≠ 0 → y ^ n = algebraMap F L a →
      (∀ σ τ : Gal(L/F), τ (σ y) = σ (τ y)) → ∃ x : F, x ^ n = a ^ B := by
  let d := (Module.finrank ℚ F).factorial
  obtain ⟨B, hB, h⟩ := central_factor d (Nat.factorial_pos _)
  refine ⟨B, hB, fun n hn y a hy ya hcomm => ?_⟩
  obtain ⟨c, r, hc, hcr⟩ := h n hn
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  have hy' : ∀ τ : Gal(L/F), (τ y) ^ n = y ^ n := fun τ => by
    rw [← map_pow, ya, τ.commutes]
  have fixed : y ^ (r+B) / (σ y) ^ r ∈ Set.range (algebraMap F L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hz : (τ y / y) ^ n = 1 := by
      rw [div_pow, hy', div_self (pow_ne_zero _ hy)]
    have ratio : (τ y / y) ^ (r+B) = (σ (τ y) / σ y) ^ r := by
      rw [← map_div₀, hσ _ hz, ← pow_mul, pow_eq_pow_mod _ hz,
        pow_eq_pow_mod (_ * r) hz, show c ^ d * r % n = (r+B) % n from hcr]
    rw [map_div₀, map_pow, map_pow, hcomm]
    rw [div_pow, div_pow] at ratio
    rw [div_eq_div_iff (by simp [hy]) (by simp [hy])] at ratio ⊢
    exact ratio.trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := fixed
  refine ⟨x, (algebraMap F L).injective ?_⟩
  rw [map_pow, hx, div_pow, map_pow, ← ya, pow_right_comm y, pow_right_comm (σ y), hy',
    pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
open Height
variable {F} {ι : Type*} [Fintype ι]
private lemma denominator (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) (B : ℕ) (hB : 0 < B) :
    ∃ D > 0, ∀ (x : F) (n : ℕ), 0 < n → ∀ e : ι → ℕ, (∀ i, e i < n) →
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * D := by
  have one_x (x : F) : ∃ d > 0, ∀ n : ℕ, 0 < n → ∀ e : ι → ℕ,
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * d := by
    by_cases h : ∃ d > 0, ∃ e : ι → ℕ, x ^ d = (∏ i, a i ^ e i) ^ B
    · obtain ⟨d, hd, f, hf⟩ := h
      refine ⟨d, hd, fun n _ e he i => ⟨f i, ?_⟩⟩
      have hz : (fun j => (↑(e j * B * d) : ℤ) - ↑(f j * B * n)) = 0 := by
        apply hi
        simp only [zpow_sub₀ (ha _), zpow_natCast, pow_mul, Finset.prod_div_distrib,
          Finset.prod_pow]
        have hne : (∏ j, a j ^ f j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)
        rw [← he, pow_right_comm x, hf, div_self (pow_ne_zero _ (pow_ne_zero _ hne))]
      have hz' := Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun hz i))
      rw [mul_right_comm (e i), mul_right_comm (f i)] at hz'
      rw [mul_right_cancel₀ hB.ne' hz', mul_comm]
    · exact ⟨1, Nat.zero_lt_one, fun n hn e he => (h ⟨n, hn, e, he⟩).elim⟩
  choose d hd hd' using one_x
  let C : ℝ := B * ∑ i, logHeight₁ (a i)
  have fin := NumberField.finite_setOfPred_logHeight₁_le F C
  refine ⟨∏ x ∈ fin.toFinset, d x, Finset.prod_pos fun x _ => hd x,
    fun x n hn e he eq i => ?_⟩
  refine (hd' x n hn e eq i).trans
    (mul_dvd_mul_left _ (Finset.dvd_prod_of_mem d (a := x) ?_))
  rw [fin.mem_toFinset]
  change logHeight₁ x ≤ B * ∑ i, logHeight₁ (a i)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← logHeight₁_pow, eq, logHeight₁_pow, mul_left_comm (n:ℝ), Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (logHeight₁_prod_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [logHeight₁_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (he j).le) (zero_le_logHeight₁ _)
private lemma root_character [CharZero L] [IsAlgClosed L] {n : ℕ} [NeZero n]
    (φ : (ι → rootsOfUnity n L) →* L) :
    ∃ e : ι → ℕ, (∀ i, e i < n) ∧ ∀ y, φ y = ∏ i, ((y i).val : L) ^ e i := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  let z := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  have zn : z ^ n = 1 :=
    rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z n).trans hζ.pow_eq_one)
  have hn (i : ι) : φ (Pi.mulSingle i z) ^ n = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, zn, Pi.mulSingle_one, map_one]
  choose e he he' using fun i => hζ.eq_pow_of_pow_eq_one (hn i)
  refine ⟨e, he, fun y => ?_⟩
  calc
    _ = φ (∏ i : ι, Pi.mulSingle i (y i)) := by
      congr 1
      funext i
      rw [Finset.prod_apply, Finset.prod_pi_mulSingle, if_pos (Finset.mem_univ _)]
    _ = _ := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp (y i).2)
      have h : z ^ k = y i :=
        rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z k).trans hk)
      rw [← h, Pi.mulSingle_pow, map_pow, ← he', rootsOfUnity.coe_pow, pow_right_comm]
      rfl
private def rootFix (F L : Type*) [Field F] [Field L] [Algebra F L] : Subgroup Gal(L/F) where
  carrier := {σ | ∀ n : ℕ, 0 < n → ∀ z : L, z ^ n = 1 → σ z = z}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' {σ τ} h k n hn z hz := by rw [AlgEquiv.mul_apply, k n hn z hz, h n hn z hz]
  inv_mem' {σ} h n hn z hz := σ.symm_apply_eq.mpr (h n hn z hz).symm
omit [NumberField F] [IsAlgClosure F L] in
private lemma rootFix_commute (y : L) (h : ∀ σ : rootFix F L, σ.val y = y)
    (σ τ : Gal(L/F)) : τ (σ y) = σ (τ y) := by
  have hm : (σ * τ).symm * (τ * σ) ∈ rootFix F L := by
    intro n hn z hz
    rw [AlgEquiv.mul_apply, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, σ z = z ^ a :=
      map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq z hz)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, τ z = z ^ b :=
      map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq z hz)
    rw [ha, hb, map_pow, map_pow, ha, hb, pow_right_comm]
  exact (σ * τ).symm_apply_eq.mp (h ⟨_, hm⟩)
omit [NumberField F] [IsAlgClosure F L] [Fintype ι] in
private lemma kummer_hom (a : ι → F) (b : ι → L) {n : ℕ} [NeZero n] (hb : ∀ i, b i ≠ 0)
    (hb' : ∀ i, b i ^ n = algebraMap F L (a i)) :
    ∃ κ : rootFix F L →* (ι → rootsOfUnity n L),
      ∀ σ i, ((κ σ i).val : L) = σ.val (b i) / b i := by
  have h (σ : rootFix F L) (i : ι) : (σ.val (b i) / b i) ^ n = 1 := by
    have hfix : (σ.val (b i)) ^ n = b i ^ n := by rw [← map_pow, hb', σ.val.commutes]
    rw [div_pow, hfix, div_self (pow_ne_zero _ (hb _))]
  refine ⟨{ toFun := fun σ i => rootsOfUnity.mkOfPowEq _ (h σ i)
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ => rfl⟩
  · exact funext fun i => rootsOfUnity.coe_injective (div_self (hb i))
  · intro σ τ
    funext i
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val (b i)) / b i = (σ.val (b i) / b i) * (τ.val (b i) / b i)
    rw [mul_comm, ← σ.property n (NeZero.pos n) _ (h τ i), map_div₀,
      div_mul_div_cancel₀ (by simp [hb])]
theorem kummer (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ m : ℕ, 0 < m → ∀ z : L, z ^ m = 1 → σ z = z) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := Algebra.charZero_of_charZero F L
  obtain ⟨B, hB, hdesc⟩ := descend_power F L
  obtain ⟨D, hD, hden⟩ := denominator a ha hi B hB
  refine ⟨D, hD, fun n hn b hb y hy => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom L a b hb0 hb
  let v : ι → rootsOfUnity n L := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ D ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff L _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character L ((Units.coeHom L).comp φ)
  change ∀ z, (φ z : L) = ∏ i, ((z i).val : L) ^ e i at he'
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = algebraMap F L (∏ i, a i ^ e i) := by
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb, map_pow]
  have fixed (σ : rootFix F L) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  obtain ⟨x, hx⟩ := hdesc n hn u _ hu hun (rootFix_commute L u fixed)
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨k, hk⟩ := hden x n hn e he hx i
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, ← pow_mul, mul_comm, hk, pow_mul]
  change ((y i) ^ n) ^ k = 1
  rw [hy, one_pow]
omit [NumberField F] [IsAlgClosure F L] in
private lemma pow_fix_roots (a : ι → F) {d : ℕ} (hd : 0 < d) :
    ∃ m > 0, ∀ (σ : Gal(L/F)) (i : ι) (x : L),
      x ^ d = algebraMap F L (a i) → (σ ^ m) x = x := by
  classical
  let s : Set L := {x | ∃ i, x ^ d = algebraMap F L (a i)}
  have fs : s.Finite := by
    simp only [s, Set.ofPred_exists]
    refine Set.finite_iUnion fun i => ?_
    apply (Polynomial.nthRoots d (algebraMap F L (a i))).toFinset.finite_toSet.subset
    intro x hx
    simpa [Polynomial.mem_nthRoots hd] using hx
  have : Finite s := fs
  have inv (σ : Gal(L/F)) (x : L) : x ∈ s ↔ σ.toEquiv x ∈ s := by
    refine exists_congr fun i => ?_
    change _ ↔ σ x ^ d = _
    rw [← map_pow]
    exact σ.injective.eq_iff.symm.trans (by rw [σ.commutes])
  let ρ : Gal(L/F) →* Equiv.Perm s :=
    { toFun := fun σ => σ.toEquiv.subtypeEquiv (inv σ)
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  let m := Nat.card (Equiv.Perm s)
  refine ⟨m, Nat.card_pos, fun σ i x h => ?_⟩
  have e : ρ (σ ^ m) = 1 := (map_pow _ _ _).trans pow_card_eq_one'
  exact congrArg (fun p : Equiv.Perm s => (p ⟨x, i, h⟩).val) e
theorem joint (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∃ E > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) → ∀ c : ℕ, c.Coprime n →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ E)) := by
  obtain ⟨D, hD, h⟩ := kummer L a ha hi
  obtain ⟨m, hm, hm'⟩ := pow_fix_roots L a hD
  let d := (Module.finrank ℚ F).factorial
  refine ⟨D, hD, d*m, Nat.mul_pos (Nat.factorial_pos _) hm,
    fun n hn b hb y hy c hc => ?_⟩
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  let τ := σ ^ m
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (b i) hD
  have bx (i : ι) : b i ≠ 0 := by
    intro he
    simpa [he, zero_pow hn.ne', ha] using (hb i).symm
  have hy' (i : ι) : (x i / τ (x i) * y i) ^ n = 1 := by
    have hxn : (x i ^ n) ^ D = algebraMap F L (a i) := by rw [pow_right_comm, hx, hb]
    have h0 : x i ^ n ≠ 0 := by
      intro he
      simpa [he, zero_pow hD.ne', ha] using hxn.symm
    rw [mul_pow, hy, mul_one, div_pow, ← map_pow, show τ (x i ^ n) = _ from hm' σ i _ hxn,
      div_self h0]
  obtain ⟨ρ, hρ, hρ'⟩ := h n hn (fun i => τ (b i))
    (fun i => by rw [← map_pow, hb, τ.commutes]) _ hy'
  refine ⟨ρ * τ, fun i => ?_, fun z hz => ?_⟩
  · rw [AlgEquiv.mul_apply, hρ, mul_pow, div_pow, ← map_pow, hx, ← mul_assoc,
      mul_div_cancel₀ _ (by simp [bx])]
  · rw [AlgEquiv.mul_apply, hρ' n hn _ (by rw [← map_pow, hz, map_one]), pow_mul]
    suffices ∀ t : ℕ, (σ ^ t) z = z ^ ((c ^ d) ^ t) from this _
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ z hz, map_pow, ih, ← pow_mul, pow_succ]
end OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
end
end
end

-- Shared.Matrix.Shift
section
section
open Matrix
namespace OAI.NumberTheory.Transcendence
variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}
public def ShiftGE [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j < a → M i j = 0
public def ShiftHomog [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j ≠ a → M i j = 0
public def shiftPart [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Matrix m n R :=
  .of fun i j => if d i - e j = a then M i j else 0
theorem ShiftHomog.ge [Zero R] (h : ShiftHomog d e a M) : ShiftGE d e a M :=
  fun _ _ hij => h hij.ne
theorem ShiftGE.down [Zero R] (h : ShiftGE d e a M) (hle : b ≤ a) :
    ShiftGE d e b M := fun _ _ hij => h (hij.trans_le hle)
namespace ShiftGE
protected theorem zero [Zero R] : ShiftGE d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftGE d e a M) (s : S) : ShiftGE d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftGE d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftGE d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    ShiftGE d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k < a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    ShiftGE d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    ShiftGE d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftGE
namespace ShiftHomog
protected theorem zero [Zero R] : ShiftHomog d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftHomog d e a M) (s : S) : ShiftHomog d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftHomog d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftHomog d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k ≠ a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f 0 N) :
    ShiftHomog d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e 0 M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftHomog
theorem shiftPart_apply [Zero R] (i) (j) :
    shiftPart d e a M i j = if d i - e j = a then M i j else 0 := rfl
theorem shiftHomog_shiftPart [Zero R] :
    ShiftHomog d e a (shiftPart d e a M) := by
  intro i j hij
  rw [shiftPart_apply, if_neg hij]
theorem ShiftHomog.part_eq [Zero R] (h : ShiftHomog d e a M) :
    shiftPart d e a M = M := by
  ext i j
  rw [shiftPart_apply]
  split
  · rfl
  · exact (h ‹_›).symm
theorem ShiftGE.of_part_zero [Zero R] (h : ShiftGE d e a M)
    (hz : shiftPart d e a M = 0) : ShiftGE d e (a+1) M := by
  intro i j hij
  rcases (Int.lt_add_one_iff.mp hij).eq_or_lt with eq|lt'
  · simpa only [shiftPart_apply, if_pos eq, Matrix.zero_apply] using congr($hz i j)
  · exact h lt'
theorem ShiftGE.sub_part [AddGroup R] (h : ShiftGE d e a M) :
    ShiftGE d e (a+1) (M - shiftPart d e a M) :=
  (h.sub shiftHomog_shiftPart.ge).of_part_zero <| by
    ext i j
    simp only [shiftPart_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> simp
theorem ShiftGE.part_zero [Zero R] (h : ShiftGE d e b M) (hab : a < b) :
    shiftPart d e a M = 0 := by
  ext i j
  rw [shiftPart_apply]
  split
  · exact h (by omega)
  · rfl
theorem ShiftGE.part_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    shiftPart d f (a+b) (M*N) = shiftPart d e a M * shiftPart e f b N := by
  ext i j
  rw [shiftPart_apply]
  split
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftPart_apply, shiftPart_apply]
    rcases lt_trichotomy (d i - e k) a with hlt|heq|hgt
    · rw [if_neg hlt.ne, h hlt, zero_mul, zero_mul]
    · rw [if_pos heq, if_pos (by omega)]
    · rw [if_neg hgt.ne', h' (i := k) (j := j) (by omega), mul_zero, zero_mul]
  · exact ((shiftHomog_shiftPart.mul shiftHomog_shiftPart) ‹_›).symm
protected theorem ShiftHomog.diagonal [DecidableEq m] [Zero R] (d : m → ℤ) (v : m → R) :
    ShiftHomog d d 0 (diagonal v) :=
  fun i j hij => diagonal_apply_ne _ (by rintro rfl; simp at hij)
protected theorem ShiftHomog.one [DecidableEq m] [Zero R] [One R] :
    ShiftHomog d d 0 (1 : Matrix m m R) :=
  ShiftHomog.diagonal _ _
protected theorem ShiftGE.one [DecidableEq m] [Zero R] [One R] :
    ShiftGE d d 0 (1 : Matrix m m R) := ShiftHomog.one.ge
@[simp]
theorem shiftPart_zero_one [DecidableEq m] [Zero R] [One R] :
    shiftPart d d 0 (1 : Matrix m m R) = 1 := ShiftHomog.one.part_eq
section
variable [DecidableEq m] [Fintype m] {A : Matrix m m R}
theorem ShiftGE.pow [Semiring R] (h : ShiftGE d d a A) (k : ℕ) :
    ShiftGE d d (k * a) (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h
theorem ShiftGE.isNilpotent [Semiring R] (h : ShiftGE d d 1 A) :
    IsNilpotent A := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : m × m => d ij.1 - d ij.2)).bddAbove
  refine ⟨b.toNat + 1, ?_⟩
  ext i j
  exact h.pow _ (lt_of_le_of_lt (hb (Set.mem_range_self (i,j))) (by simp only [Nat.cast_add, Nat.cast_one]; omega))
end
theorem shiftGE_zero_iff [Zero R] (A : Matrix m m R) :
    ShiftGE d d 0 A ↔ A.BlockTriangular (fun i => OrderDual.toDual (d i)) := by
  constructor
  · exact fun h i j hij => h (sub_neg.mpr hij)
  · exact fun h i j hij => h (show d i < d j from sub_neg.mp hij)
protected theorem ShiftGE.inv [DecidableEq m] [Fintype m] [CommRing R] {A : GL m R}
    (h : ShiftGE d d 0 A.val) : ShiftGE d d 0 (A⁻¹).val := by
  let := A.invertible
  rw [Matrix.GeneralLinearGroup.coe_inv, shiftGE_zero_iff]
  exact blockTriangular_inv_of_blockTriangular ((shiftGE_zero_iff _).mp h)
public def gradeUnit [DecidableEq m] [Fintype m] [CommRing R]
    (d : m → ℤ) : Rˣ →* GL m R where
  toFun x :=
    { val := diagonal (fun i => (x ^ d i).val)
      inv := diagonal (fun i => ((x ^ d i)⁻¹).val)
      val_inv := by rw [diagonal_mul_diagonal]; simp
      inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := by
    apply Units.ext
    change diagonal _ = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    simp [mul_zpow]
theorem gradeUnit_val [DecidableEq m] [Fintype m] [CommRing R]
    (x : Rˣ) : (gradeUnit d x).val = diagonal (fun i => (x ^ d i).val) := rfl
public def TriDeg [DecidableEq m] [Field R]
    (d : m → ℤ) (x : R) (A : Matrix m m R) : Prop :=
  ∀ i j, d i ≤ d j → A i j = if i = j then x ^ d i else 0
namespace TriDeg
variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}
theorem ge (h : TriDeg d x A) : ShiftGE d d 0 A := by
  intro i j hij
  rw [h i j (by omega), if_neg]
  rintro rfl
  omega
theorem part (h : TriDeg d x A) :
    shiftPart d d 0 A = diagonal (fun i => x ^ d i) := by
  ext i j
  rw [shiftPart_apply, diagonal_apply]
  split
  · exact h i j (by omega)
  · rw [if_neg]; rintro rfl; omega
theorem mk (h : ShiftGE d d 0 A)
    (p : shiftPart d d 0 A = diagonal (fun i => x ^ d i)) : TriDeg d x A := by
  intro i j hij
  rcases hij.eq_or_lt with hij|hij
  · simpa only [shiftPart_apply, if_pos (sub_eq_zero.mpr hij), diagonal_apply] using
      congr($p i j)
  · rw [if_neg (ne_of_apply_ne _ hij.ne)]
    exact h (sub_neg.mpr hij)
theorem map [Field S] (h : TriDeg d x A) (σ : R →+* S) :
    TriDeg d (σ x) (A.map σ) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, apply_ite σ, map_zero, map_zpow₀]
protected theorem one : TriDeg d 1 (1 : Matrix m m R) :=
  fun i j _ => by simp [Matrix.one_apply]
protected theorem diagonal : TriDeg d x (diagonal (fun i => x ^ d i)) :=
  fun _ _ _ => diagonal_apply ..
theorem sub_one (h : TriDeg d 1 A) : ShiftGE d d 1 (A - 1) := by
  simpa [h.part] using h.ge.sub_part
variable [Fintype m]
theorem grade (x : Rˣ) : TriDeg d x.val (gradeUnit d x).val := by
  rw [gradeUnit_val]
  simp_rw [Units.val_zpow_eq_zpow_val]
  exact .diagonal
theorem part_val {x : Rˣ} (h : TriDeg d x.val A) :
    shiftPart d d 0 A = (gradeUnit d x).val := by
  rw [h.part, gradeUnit_val]
  simp
theorem mul (h : TriDeg d x A) (h' : TriDeg d y B) : TriDeg d (x*y) (A*B) := by
  refine mk (h.ge.mul_zero h'.ge) ?_
  have hp := h.ge.part_mul h'.ge
  rw [add_zero] at hp
  rw [hp, h.part, h'.part, diagonal_mul_diagonal]
  simp [mul_zpow]
theorem isNilpotent_sub_one (h : TriDeg d 1 A) : IsNilpotent (A - 1) :=
  h.sub_one.isNilpotent
theorem isUnit (h : TriDeg d x A) (hx : x ≠ 0) : IsUnit A := by
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A at h
  have hm := (grade u⁻¹).mul h
  rw [Units.inv_mul] at hm
  have hunit := hm.isNilpotent_sub_one.isUnit_one_add
  rw [add_sub_cancel] at hunit
  simpa using (gradeUnit d u⁻¹)⁻¹.isUnit.mul hunit
protected theorem inv {A : GL m R} (h : TriDeg d x A.val) (hx : x ≠ 0) :
    TriDeg d (x⁻¹) (A⁻¹).val := by
  refine mk h.ge.inv ?_
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A.val at h
  have hp := h.ge.part_mul h.ge.inv
  rw [add_zero, Units.mul_inv, shiftPart_zero_one, h.part_val] at hp
  have he := congrArg ((gradeUnit d u)⁻¹.val * ·) hp
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one, ← map_inv] at he
  rw [← he, gradeUnit_val]
  simp [u]
end TriDeg
end OAI.NumberTheory.Transcendence
end
end

-- Shared.TatePeriod
section
section
noncomputable section
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence
public def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
public def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero
@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl
@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]
@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I
end OAI.NumberTheory.Transcendence
end
end
end

-- Groups.RSys.Rect
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
variable {l m n p : Type*} {R : Type*} [CommRing R]
section
variable [Fintype m]
lemma mat_cancel_left {A : Matrix l m R} (hA : Injective A.mulVec) {B C : Matrix m n R}
    (h : A * B = A * C) : B = C := by
  have hc (j : n) : B.col j = C.col j := hA (congrArg (fun M => col M j) h)
  exact Matrix.ext fun _ j => congrFun (hc j) _
lemma mbij_one [DecidableEq m] : Bijective (1 : Matrix m m R).mulVec :=
  (glLinear (1 : GL m R)).bijective
lemma minj_one [DecidableEq m] : Injective (1 : Matrix m m R).mulVec := mbij_one.1
lemma msurj_one [DecidableEq m] : Surjective (1 : Matrix m m R).mulVec := mbij_one.2
lemma mbij_gl [DecidableEq m] (a : GL m R) : Bijective a.val.mulVec :=
  (glLinear a).bijective
lemma minj_gl [DecidableEq m] (a : GL m R) : Injective a.val.mulVec := (mbij_gl a).1
lemma msurj_gl [DecidableEq m] (a : GL m R) : Surjective a.val.mulVec := (mbij_gl a).2
variable [Fintype n]
lemma mat_cancel_right {B : Matrix m n R} (hB : Surjective B.mulVec) {A C : Matrix l m R}
    (h : A * B = C * B) : A = C := by
  apply mulVec_injective
  funext y
  obtain ⟨x, rfl⟩ := hB y
  rw [mulVec_mulVec, mulVec_mulVec, h]
variable {A : Matrix l m R} {B : Matrix m n R}
lemma mat_mul_mulVec (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).mulVec = A.mulVec ∘ B.mulVec :=
  funext fun _ => (mulVec_mulVec ..).symm
lemma minj_mul (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma msurj_mul (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma mbij_mul (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (A * B).mulVec := by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma minj_of_mul (h : Injective (A * B).mulVec) : Injective B.mulVec := by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma msurj_of_mul (h : Surjective (A * B).mulVec) : Surjective A.mulVec := by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma minj_of_leftInverse [DecidableEq n] {C : Matrix n m R}
    (h : C * B = 1) : Injective B.mulVec :=
  minj_of_mul (A := C) (by rw [h]; exact minj_one)
lemma msurj_of_rightInverse [DecidableEq m] {C : Matrix n m R}
    (h : B * C = 1) : Surjective B.mulVec :=
  msurj_of_mul (B := C) (by rw [h]; exact msurj_one)
lemma exists_mat_inverse [DecidableEq m] [DecidableEq n] (h : Bijective B.mulVec) :
    ∃ C : Matrix n m R, C * B = 1 ∧ B * C = 1 := by
  obtain ⟨C, hC⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.2
  refine ⟨C, mat_cancel_left h.1 ?_, hC⟩
  rw [← Matrix.mul_assoc, hC, Matrix.one_mul, Matrix.mul_one]
end
section
variable [Fintype m] [Fintype n]
variable {A : Matrix l m R} {B : Matrix m n R}
lemma minj_mul_iff_left (h : Bijective B.mulVec) :
    Injective (A * B).mulVec ↔ Injective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff' _ h
lemma minj_mul_iff_right (h : Injective A.mulVec) :
    Injective (A * B).mulVec ↔ Injective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff h _
lemma msurj_mul_iff_left (h : Surjective B.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff _ h
lemma msurj_mul_iff_right (h : Bijective A.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff' h _
lemma mbij_mul_iff_left (h : Bijective B.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective A.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff _ h
lemma mbij_mul_iff_right (h : Bijective A.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective B.mulVec := by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff' h _
end
section
variable [Fintype m] [DecidableEq m]
lemma gl_inv_mul_cancel_left (g : GL m R) (A : Matrix m n R) :
    (g⁻¹).val * (g.val * A) = A := by
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma gl_mul_inv_cancel_left (g : GL m R) (A : Matrix m n R) :
    g.val * ((g⁻¹).val * A) = A :=
  gl_inv_mul_cancel_left (g⁻¹) A
lemma gl_mul_inv_cancel_right (A : Matrix n m R) (g : GL m R) :
    A * g.val * (g⁻¹).val = A := by
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma gl_inv_mul_cancel_right (A : Matrix n m R) (g : GL m R) :
    A * (g⁻¹).val * g.val = A :=
  gl_mul_inv_cancel_right A (g⁻¹)
lemma gl_inv_mul_eq {g : GL m R} {A B : Matrix m n R} :
    (g⁻¹).val * A = B ↔ A = g.val * B :=
  ⟨by rintro rfl; rw [gl_mul_inv_cancel_left], by rintro rfl; rw [gl_inv_mul_cancel_left]⟩
lemma gl_mul_inv_eq {g : GL m R} {A B : Matrix n m R} :
    A * (g⁻¹).val = B ↔ A = B * g.val :=
  ⟨by rintro rfl; rw [gl_inv_mul_cancel_right], by rintro rfl; rw [gl_mul_inv_cancel_right]⟩
lemma eq_gl_inv_mul {g : GL m R} {A B : Matrix m n R} :
    A = (g⁻¹).val * B ↔ g.val * A = B :=
  eq_comm.trans (gl_inv_mul_eq.trans eq_comm)
lemma eq_gl_mul_inv {g : GL m R} {A B : Matrix n m R} :
    A = B * (g⁻¹).val ↔ A * g.val = B :=
  eq_comm.trans (gl_mul_inv_eq.trans eq_comm)
lemma gl_inv_mulVec_cancel (g : GL m R) (v : m → R) : (g⁻¹).val *ᵥ g.val *ᵥ v = v := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
lemma gl_mulVec_inv_cancel (g : GL m R) (v : m → R) : g.val *ᵥ (g⁻¹).val *ᵥ v = v :=
  gl_inv_mulVec_cancel (g⁻¹) v
end
section
variable {x x' x'' y y' y'' z z' : Type*} [Fintype x'] [Fintype y]
variable {f : Matrix y x R} {f' : Matrix y' x' R}
variable {A : Matrix x' x R} {B : Matrix y' y R}
lemma msq_mulVec [Fintype x] (h : f' * A = B * f) (v : x → R) :
    f' *ᵥ A *ᵥ v = B *ᵥ f *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
lemma msq_comp [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hg : g' * B = C * g) (hf : f' * A = B * f) :
    g' * f' * A = C * (g * f) := by
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
lemma msq_mul [Fintype x''] [Fintype y']
    {f'' : Matrix y'' x'' R} {A' : Matrix x'' x' R} {B' : Matrix y'' y' R}
    (h' : f'' * A' = B' * f') (h : f' * A = B * f) :
    f'' * (A' * A) = B' * B * f :=
  (msq_comp h'.symm h.symm).symm
lemma msq_cancel_left [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hg : g' * B = C * g) (hi : Injective g'.mulVec) (h : g' * f' * A = C * (g * f)) :
    f' * A = B * f := by
  apply mat_cancel_left hi
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hg, Matrix.mul_assoc]
lemma msq_cancel_right [Fintype x] [Fintype y'] [Fintype z]
    {g : Matrix z y R} {g' : Matrix z' y' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hs : Surjective f.mulVec) (h : g' * f' * A = C * (g * f)) :
    g' * B = C * g := by
  apply mat_cancel_right hs
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hf, ← Matrix.mul_assoc, h]
lemma msq_map {S : Type*} [CommRing S] (φ : R →+* S) (h : f' * A = B * f) :
    f'.map φ * A.map φ = B.map φ * f.map φ := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]
lemma msq_id [Fintype x] [DecidableEq x] [DecidableEq x'] (A : Matrix x' x R) :
    (1 : Matrix x' x' R) * A = A * (1 : Matrix x x R) := by
  rw [Matrix.one_mul, Matrix.mul_one]
lemma msq_zero (A : Matrix x' x R) (B : Matrix y' y R) :
    (0 : Matrix y' x' R) * A = B * (0 : Matrix y x R) := by
  rw [Matrix.zero_mul, Matrix.mul_zero]
lemma msq_fromRows [Fintype z] {g : Matrix z x R} {g' : Matrix z' x' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hg : g' * A = C * g) :
    fromRows f' g' * A = fromBlocks B 0 0 C * fromRows f g := by
  rw [fromRows_mul, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    zero_add, hf, hg]
lemma msq_fromCols [Fintype z'] {g : Matrix y z R} {g' : Matrix y' z' R} {C : Matrix z' z R}
    (hf : f' * A = B * f) (hg : g' * C = B * g) :
    fromCols f' g' * fromBlocks A 0 0 C = B * fromCols f g := by
  rw [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero,
    zero_add, hf, hg]
variable {w w' : Type*} [Fintype z'] [Fintype w]
variable {g : Matrix w z R} {g' : Matrix w' z' R}
variable {C : Matrix z' z R} {D : Matrix w' w R}
lemma msq_sum (hf : f' * A = B * f) (hg : g' * C = D * g) :
    fromBlocks f' 0 0 g' * fromBlocks A 0 0 C = fromBlocks B 0 0 D * fromBlocks f 0 0 g := by
  simp only [fromBlocks_multiply, hf, hg, Matrix.zero_mul, Matrix.mul_zero]
lemma msq_tens (hf : f' * A = B * f) (hg : g' * C = D * g) :
    (f' ⊗ₖ g') * (A ⊗ₖ C) = (B ⊗ₖ D) * (f ⊗ₖ g) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hf, hg]
end
section
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma msq_inv (h : f' * a.val = b.val * f) :
    f * (a⁻¹).val = (b⁻¹).val * f' := by
  rw [gl_mul_inv_eq, Matrix.mul_assoc, h, gl_inv_mul_cancel_left]
lemma msq_dual (h : f' * a.val = b.val * f) :
    f'ᵀ * (glDual b).val = (glDual a).val * fᵀ := by
  rw [glDual_val, glDual_val, ← transpose_mul, ← transpose_mul, msq_inv h]
end
section
variable [Fintype n] (A : Matrix l m R) (B : Matrix m n R)
lemma mat_mem_ker {v : n → R} : v ∈ B.mulVecLin.ker ↔ B *ᵥ v = 0 := .rfl
lemma mat_mem_range {v : m → R} : v ∈ B.mulVecLin.range ↔ ∃ w, B *ᵥ w = v := .rfl
lemma mat_range_eq_top : B.mulVecLin.range = ⊤ ↔ Surjective B.mulVec :=
  LinearMap.range_eq_top
lemma mat_ker_eq_bot : B.mulVecLin.ker = ⊥ ↔ Injective B.mulVec :=
  LinearMap.ker_eq_bot
lemma mat_range_le {S : Submodule R (m → R)} :
    B.mulVecLin.range ≤ S ↔ ∀ j, B.col j ∈ S := by
  rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  rfl
lemma mat_col_mem_range (j : n) : B.col j ∈ B.mulVecLin.range :=
  (mat_range_le B).mp le_rfl j
lemma mat_mulVecLin_injective : Injective (mulVecLin (m := m) (n := n) (R := R)) :=
  fun _ _ h => mulVec_injective (congrArg DFunLike.coe h)
variable [Fintype m]
lemma mat_range_le_ker : B.mulVecLin.range ≤ A.mulVecLin.ker ↔ A * B = 0 := by
  rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, ← mulVecLin_zero,
    mat_mulVecLin_injective.eq_iff]
lemma mat_range_mul :
    (A * B).mulVecLin.range = B.mulVecLin.range.map A.mulVecLin := by
  rw [mulVecLin_mul, LinearMap.range_comp]
lemma mat_ker_mul :
    (A * B).mulVecLin.ker = A.mulVecLin.ker.comap B.mulVecLin := by
  rw [mulVecLin_mul, LinearMap.ker_comp]
lemma mat_range_mul_le : (A * B).mulVecLin.range ≤ A.mulVecLin.range := by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range ..
lemma mat_le_ker_mul : B.mulVecLin.ker ≤ (A * B).mulVecLin.ker := by
  rw [mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp ..
variable {A B}
lemma mat_range_mul_of_surjective (h : Surjective B.mulVec) :
    (A * B).mulVecLin.range = A.mulVecLin.range := by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_of_range_eq_top _ ((mat_range_eq_top B).mpr h)
lemma mat_ker_mul_of_injective (h : Injective A.mulVec) :
    (A * B).mulVecLin.ker = B.mulVecLin.ker := by
  rw [mulVecLin_mul]
  exact LinearMap.ker_comp_of_ker_eq_bot _ ((mat_ker_eq_bot A).mpr h)
variable {C : Matrix l n R}
lemma mat_range_lift (h : C.mulVecLin.range ≤ A.mulVecLin.range) :
    ∃ B : Matrix m n R, A * B = C := by
  choose v hv using show ∀ j, ∃ w, A *ᵥ w = C.col j from (mat_range_le C).mp h
  exact ⟨(of v)ᵀ, Matrix.ext fun i j => congrFun (hv j) i⟩
lemma mat_range_lift_eq [DecidableEq m] [Fintype l] {D : Matrix m l R}
    (hD : D * A = 1) (h : C.mulVecLin.range ≤ A.mulVecLin.range) :
    A * (D * C) = C := by
  obtain ⟨B, rfl⟩ := mat_range_lift h
  rw [← Matrix.mul_assoc D, hD, Matrix.one_mul]
lemma mat_ker_desc_eq [DecidableEq m] {D : Matrix n m R}
    (hD : B * D = 1) (h : B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    C * D * B = C := by
  classical
  have hr : (D * B - (1 : Matrix n n R)).mulVecLin.range ≤ B.mulVecLin.ker := by
    rw [mat_range_le_ker, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hD, Matrix.one_mul, sub_self]
  have := (mat_range_le_ker ..).mp (hr.trans h)
  rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
lemma mat_ker_desc (hB : Surjective B.mulVec) (h : B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    ∃ A : Matrix l m R, A * B = C := by
  classical
  obtain ⟨D, hD⟩ := mulVec_surjective_iff_exists_right_inverse.mp hB
  exact ⟨_, mat_ker_desc_eq hD h⟩
end
section
variable [Fintype n] [DecidableEq n]
public def glSub (a : GL n R) : Submodule R (n → R) ≃o Submodule R (n → R) :=
  Submodule.orderIsoMapComap (glLinear a)
variable (a b : GL n R) (S : Submodule R (n → R))
lemma glSub_eq_map : glSub a S = S.map a.val.mulVecLin := rfl
lemma mem_glSub {v : n → R} : v ∈ glSub a S ↔ (a⁻¹).val *ᵥ v ∈ S :=
  Submodule.mem_map_equiv (e := glLinear a) S
lemma glSub_eq_comap : glSub a S = S.comap (a⁻¹).val.mulVecLin :=
  Submodule.ext fun _ => mem_glSub ..
lemma glSub_inv : glSub (a⁻¹) = (glSub a).symm :=
  OrderIso.ext (funext (glSub_eq_comap (a⁻¹)))
lemma glSub_symm : (glSub a).symm = glSub (a⁻¹) := (glSub_inv a).symm
lemma gl_mem_glSub {v : n → R} : a.val *ᵥ v ∈ glSub a S ↔ v ∈ S := by
  rw [mem_glSub, gl_inv_mulVec_cancel]
lemma glSub_one : glSub 1 S = S := by
  rw [glSub_eq_map, Units.val_one, mulVecLin_one, Submodule.map_id]
lemma glSub_mul : glSub (a * b) S = glSub a (glSub b S) := by
  rw [glSub_eq_map, glSub_eq_map, glSub_eq_map, Units.val_mul, mulVecLin_mul, Submodule.map_comp]
end
section
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma msq_glSub_map (h : f' * a.val = b.val * f) (S : Submodule R (n → R)) :
    glSub b (S.map f.mulVecLin) = (glSub a S).map f'.mulVecLin := by
  rw [glSub_eq_map, glSub_eq_map, ← Submodule.map_comp, ← Submodule.map_comp,
    ← mulVecLin_mul, ← mulVecLin_mul, h]
lemma msq_glSub_comap (h : f' * a.val = b.val * f) (S : Submodule R (m → R)) :
    glSub a (S.comap f.mulVecLin) = (glSub b S).comap f'.mulVecLin := by
  rw [glSub_eq_comap, glSub_eq_comap, ← Submodule.comap_comp, ← Submodule.comap_comp,
    ← mulVecLin_mul, ← mulVecLin_mul, msq_inv h]
lemma msq_glSub_range (h : f' * a.val = b.val * f) :
    glSub b f.mulVecLin.range = f'.mulVecLin.range := by
  rw [glSub_eq_map, ← mat_range_mul, ← h, mat_range_mul_of_surjective (msurj_gl a)]
lemma msq_glSub_ker (h : f' * a.val = b.val * f) :
    glSub a f.mulVecLin.ker = f'.mulVecLin.ker := by
  rw [glSub_eq_comap, ← mat_ker_mul, msq_inv h, mat_ker_mul_of_injective (minj_gl _)]
end
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Fields.Kaehler
section
section
noncomputable section
universe u
namespace OAI.NumberTheory.Transcendence.Fields
open IntermediateField Set KaehlerDifferential Module
variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}
section Dual
variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}
theorem exists_linearMap (h : LinearIndependent F x) (y : ι → W) :
    ∃ f : V →ₗ[F] W, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e
theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (if_neg hij))
    (fun i => (hf i i).trans (if_pos rfl))
end Dual
variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}
public def dSpan (F : Type*) [Field F] [Algebra F E] (s : Set E) : Submodule E Ω[E⁄F] :=
  Submodule.span E (D F E '' s)
theorem dSpan_mono (h : s ⊆ t) : dSpan F s ≤ dSpan F t :=
  Submodule.span_mono (image_mono h)
theorem dSpan_le {S : Submodule E Ω[E⁄F]} : dSpan F s ≤ S ↔ ∀ x ∈ s, D F E x ∈ S := by
  rw [dSpan, Submodule.span_le, image_subset_iff]; rfl
theorem D_mem_dSpan (hx : x ∈ s) : D F E x ∈ dSpan F s :=
  dSpan_le.mp le_rfl x hx
section
variable (F s t a)
@[simp] theorem dSpan_empty : dSpan F (∅ : Set E) = ⊥ := by simp [dSpan]
@[simp] theorem dSpan_univ : dSpan F (univ : Set E) = ⊤ := by
  simp [dSpan, span_range_derivation]
theorem dSpan_range : dSpan F (range a) = Submodule.span E (range (D F E ∘ a)) := by
  rw [dSpan, range_comp]
theorem dSpan_union : dSpan F (s ∪ t) = dSpan F s ⊔ dSpan F t := by
  simp [dSpan, image_union, Submodule.span_union]
end
theorem le_ker_lift {V : Type*} [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] {d : Derivation F E V} :
    dSpan F s ≤ LinearMap.ker d.liftKaehlerDifferential ↔ ∀ x ∈ s, d x = 0 := by
  simp only [dSpan_le, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]
variable [CharZero E]
open FieldDerivation in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩
open FieldDerivation in
theorem mem_dSpan : D F E x ∈ dSpan F s ↔ x ∈ (adjoin F s).acl := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d => ?_
    have h : ∀ y ∈ s, (d.restrictScalars F) y = 0 := fun y hy =>
      d.map_algebraMap ⟨y, subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))
theorem D_eq_zero : D F E x = 0 ↔ IsAlgebraic F x := by
  rw [← Submodule.mem_bot E, ← dSpan_empty, mem_dSpan, adjoin_empty, acl_bot,
    mem_algebraicClosure_iff]
theorem mem_dSpan_field : D F E x ∈ dSpan F (K : Set E) ↔ x ∈ K.acl := by
  rw [mem_dSpan, adjoin_self]
theorem dSpan_le_iff : dSpan F s ≤ dSpan F t ↔ s ⊆ (adjoin F t).acl := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl
theorem dSpan_field_le : dSpan F (K : Set E) ≤ dSpan F (L : Set E) ↔ K ≤ L.acl := by
  rw [dSpan_le_iff, adjoin_self]; rfl
section
variable (F s K L)
@[simp] theorem dSpan_adjoin : dSpan F (adjoin F s : Set E) = dSpan F s :=
  le_antisymm (dSpan_le_iff.mpr (le_acl _)) (dSpan_mono (subset_adjoin ..))
theorem dSpan_sup :
    dSpan F (↑(K ⊔ L)) = dSpan F (K : Set E) ⊔ dSpan F (L : Set E) := by
  rw [← dSpan_union, ← dSpan_adjoin F (_ ∪ _), adjoin_union, adjoin_self, adjoin_self]
theorem dSpan_adjoinSet :
    dSpan F (K.adjoinSet s : Set E) = dSpan F (K : Set E) ⊔ dSpan F s := by
  rw [adjoinSet_eq, dSpan_sup, dSpan_adjoin]
@[simp] theorem dSpan_acl : dSpan F (K.acl : Set E) = dSpan F (K : Set E) :=
  le_antisymm (dSpan_field_le.mpr le_rfl) (dSpan_mono K.le_acl)
end
theorem dSpan_eq_top : dSpan F s = ⊤ ↔ (adjoin F s).acl = ⊤ := by
  rw [eq_top_iff, eq_top_iff, ← dSpan_univ, dSpan_le_iff]
  rfl
theorem tb_iff_li_span :
    IsTranscendenceBasis F a ↔ LinearIndependent E (D F E ∘ a) ∧
      Submodule.span E (range (D F E ∘ a)) = ⊤ := by
  rw [tb_iff, ai_iff_li_differential, ← dSpan_range, dSpan_eq_top]
public def kaehlerBasis (ha : IsTranscendenceBasis F a) : Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge
@[simp] theorem kaehlerBasis_apply (ha : IsTranscendenceBasis F a) (i : ι) :
    kaehlerBasis ha i = D F E (a i) :=
  Basis.mk_apply ..
variable (F E) in
theorem rank_kaehler : Module.rank E Ω[E⁄F] = Algebra.trdeg F E := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F E
  rw [← ht.cardinalMk_eq_trdeg]
  exact Cardinal.lift_injective (kaehlerBasis ht).mk_eq_rank.symm
variable (F s) in
theorem rank_dSpan : Module.rank E (dSpan F s) = Algebra.trdeg F (adjoin F s) := by
  rw [trdeg_adjoin_eq_cRk]
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid F E).exists_isBasis s
  have he : dSpan F s = dSpan F (range ((↑) : t → E)) := by
    rw [Subtype.range_coe]
    refine le_antisymm ?_ (dSpan_mono ht.subset)
    rw [dSpan_le_iff, ← matroid_closure]
    exact ht.subset_closure
  rw [he, dSpan_range, ← ht.cardinalMk_eq_cRk]
  exact Cardinal.lift_injective (Basis.span (ai_iff_li_differential.mp
    (matroid_indep.mp ht.indep))).mk_eq_rank.symm
theorem relDegree_eq_rank (K L : IntermediateField F E) :
    K.relDegree L = Module.rank E (dSpan K (L : Set E)) :=
  (rank_dSpan ..).symm
section
omit [CharZero E]
variable (K)
public abbrev dProj : Ω[E⁄F] →ₗ[E] Ω[E⁄K] := KaehlerDifferential.map F K E E
theorem dProj_D (x : E) : dProj K (D F E x) = D K E x :=
  map_D F K E E x
theorem dProj_surjective : Function.Surjective (dProj K) :=
  KaehlerDifferential.map_surjective F K E
theorem ker_dProj : LinearMap.ker (dProj K) = dSpan F (K : Set E) := by
  refine le_antisymm ?_ (dSpan_le.mpr fun x hx => ?_)
  · have h : (⊤ : Submodule K Ω[K⁄F]) ≤
        ((dSpan F (K : Set E)).restrictScalars K).comap (KaehlerDifferential.map F F K E) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      erw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (x := (x : E)) (s := (K : Set E)) x.2
    rw [dProj, ← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@h y trivial)
  rw [LinearMap.mem_ker, dProj_D]
  exact (D K E).map_algebraMap ⟨x, hx⟩
theorem map_dSpan (s : Set E) : (dSpan F s).map (dProj K) = dSpan K s := by
  rw [dSpan, dSpan, Submodule.map_span, image_image]
  simp only [dProj_D]
theorem comap_dSpan (s : Set E) :
    (dSpan K s).comap (dProj K) = dSpan F s ⊔ dSpan F (K : Set E) := by
  rw [← map_dSpan, Submodule.comap_map_eq, ker_dProj]
theorem li_dProj_iff {v : ι → Ω[E⁄F]} :
    LinearIndependent E (dProj K ∘ v) ↔ LinearIndependent E v ∧
      Disjoint (Submodule.span E (range v)) (dSpan F (K : Set E)) := by
  rw [← ker_dProj]
  exact ⟨fun h => ⟨h.of_comp _, Submodule.range_ker_disjoint h⟩,
    fun ⟨hi, hd⟩ => hi.map hd⟩
end
theorem ai_field_iff :
    AlgebraicIndependent K a ↔ AlgebraicIndependent F a ∧
      Disjoint (dSpan F (range a)) (dSpan F (K : Set E)) := by
  have he : D K E ∘ a = dProj K ∘ (D F E ∘ a) :=
    funext fun i => (dProj_D K (a i)).symm
  rw [ai_iff_li_differential, ai_iff_li_differential, he, li_dProj_iff, dSpan_range]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
theorem deriv_ext (ha : IsTranscendenceBasis F a)
    {d d' : Derivation F E V} (h : ∀ i, d (a i) = d' (a i)) : d = d' := by
  have he : d.liftKaehlerDifferential = d'.liftKaehlerDifferential := by
    apply (kaehlerBasis ha).ext
    simpa only [kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  exact Derivation.ext fun x => by
    rw [← d.liftKaehlerDifferential_comp_D x, he, Derivation.liftKaehlerDifferential_comp_D]
theorem exists_derivation (ha : AlgebraicIndependent F a) (y : ι → V) :
    ∃ d : Derivation F E V, ∀ i, d (a i) = y i := by
  obtain ⟨g, hg⟩ := exists_linearMap (ai_iff_li_differential.mp ha) y
  exact ⟨g.compDer (D F E), hg⟩
theorem extend_derivation {A : Type*} [Field A] [Algebra F A] [Algebra A E] [Module A V]
    [IsScalarTower F A E] [IsScalarTower F A V] [IsScalarTower A E V]
    (d : Derivation F A V) :
    ∃ d' : Derivation F E V, d'.compAlgebraMap A = d := by
  have : CharZero A := CharZero.of_module E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F A
  obtain ⟨d', h⟩ := exists_derivation (hs.1.map' (IsScalarTower.toAlgHom F A E).injective)
    (fun i => d i)
  exact ⟨d', deriv_ext hs h⟩
end OAI.NumberTheory.Transcendence.Fields
end
end
end

-- MixedTate.TMatrix.Defs
section
section
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence.MixedTate
public structure TMatrix (n : Type) [DecidableEq n] [Fintype n] where
  deg : n → ℤ
  P : GL n ℂ
  triangular : TriDeg deg tatePeriod P.val
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext_iff {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n} : Eq.{1} x y ↔ Eq.{1} x.deg y.deg ∧ Eq.{1} x.P y.P := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n} : Eq.{1} x.deg y.deg → Eq.{1} x.P y.P → Eq.{1} x y := by cases x; cases y; intros; simp_all
namespace TMatrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def ofMatrix (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) : TMatrix n :=
  ⟨d, (h.isUnit tatePeriod_ne_zero).unit, h⟩
@[simp]
lemma ofMatrix_deg (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).deg = d := rfl
@[simp]
lemma ofMatrix_val (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).P.val = M := rfl
variable (p : TMatrix n)
lemma triangular_inv : TriDeg p.deg (tatePeriod⁻¹) (p.P⁻¹).val :=
  p.triangular.inv tatePeriod_ne_zero
public def unip : Matrix n n ℂ := (gradeUnit p.deg tatePeriodUnit⁻¹).val * p.P.val
lemma triDeg_unip : TriDeg p.deg 1 p.unip := by
  simpa [unip] using (TriDeg.grade tatePeriodUnit⁻¹).mul p.triangular
lemma unip_apply (i j) : p.unip i j = p.P i j / tatePeriod ^ p.deg i := by
  rw [unip, gradeUnit_val, diagonal_mul]
  simp [div_eq_inv_mul]
public def sv : Matrix n n ℂ :=
  p.P.val * (p.P⁻¹).val.map (starRingEnd ℂ) * (gradeUnit p.deg (-1)).val
lemma triDeg_sv : TriDeg p.deg 1 p.sv := by
  simpa [sv] using
    (p.triangular.mul (p.triangular_inv.map (starRingEnd ℂ))).mul (TriDeg.grade (-1))
lemma sv_nilpotent : IsNilpotent (p.sv - 1) :=
  p.triDeg_sv.isNilpotent_sub_one
public def twist (k : ℤ) : TMatrix n :=
  ofMatrix (fun i => p.deg i + k) ((tatePeriod ^ k) • p.P.val) <| by
    intro i j hij
    rw [Matrix.smul_apply, p.triangular i j (by dsimp at hij; omega)]
    split
    · rw [smul_eq_mul, mul_comm, zpow_add₀ tatePeriod_ne_zero]
    · rw [smul_zero]
@[simp]
lemma twist_deg (k : ℤ) (i : n) : (p.twist k).deg i = p.deg i + k := rfl
@[simp]
lemma twist_val (k : ℤ) : (p.twist k).P.val = (tatePeriod ^ k) • p.P.val := rfl
@[simp]
lemma twist_unip (k : ℤ) : (p.twist k).unip = p.unip := by
  ext i j
  rw [unip_apply, unip_apply, twist_val, Matrix.smul_apply, smul_eq_mul, twist_deg,
    add_comm, zpow_add₀ tatePeriod_ne_zero, mul_div_mul_left]
  exact zpow_ne_zero _ tatePeriod_ne_zero
lemma twist_val_inv (k : ℤ) :
    ((p.twist k).P⁻¹).val = (tatePeriod ^ k)⁻¹ • (p.P⁻¹).val := by
  rw [← one_mul ((p.twist k).P⁻¹).val]
  have h : ((tatePeriod ^ k)⁻¹ • (p.P⁻¹).val) * (p.twist k).P.val = 1 := by
    rw [twist_val, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀
      (zpow_ne_zero _ tatePeriod_ne_zero), one_smul, Units.inv_mul]
  rw [← h, mul_assoc, Units.mul_inv, mul_one]
@[simp]
lemma twist_sv (k : ℤ) : (p.twist k).sv = p.sv := by
  have grade : (gradeUnit (p.twist k).deg (-1:ℂˣ)).val =
      ((-1 : ℂ) ^ k) • (gradeUnit p.deg (-1)).val := by
    rw [gradeUnit_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (neg_ne_zero.mpr one_ne_zero : (-1:ℂ) ≠ 0), mul_comm]
  rw [sv, sv, twist_val, twist_val_inv, grade,
    Matrix.map_smulₛₗ _ (starRingEnd ℂ) _ (fun _ => map_mul _ _ _),
    map_inv₀, map_zpow₀, conj_tatePeriod,
    mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    smul_smul, ← mul_zpow, neg_one_mul, smul_smul, mul_inv_cancel₀, one_smul]
  exact zpow_ne_zero _ (neg_ne_zero.mpr tatePeriod_ne_zero)
lemma sv_intertwine (q : TMatrix m) (f fB : Matrix m n ℂ)
    (deg : ShiftHomog q.deg p.deg 0 f)
    (period : f * p.P.val = q.P.val * fB)
    (real : f.map (starRingEnd ℂ) = f)
    (realB : fB.map (starRingEnd ℂ) = fB) :
    f * p.sv = q.sv * f := by
  have hi : fB * (p.P⁻¹).val = (q.P⁻¹).val * f := by
    have := congrArg (fun x : Matrix m n ℂ => (q.P⁻¹).val * x * (p.P⁻¹).val) period.symm
    rw [← Matrix.mul_assoc _ _ fB, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    exact this
  have hi' := congrArg (fun x : Matrix m n ℂ => x.map (starRingEnd ℂ)) hi
  rw [Matrix.map_mul, Matrix.map_mul, real, realB] at hi'
  have hg : f * (gradeUnit p.deg (-1:ℂˣ)).val = (gradeUnit q.deg (-1:ℂˣ)).val * f := by
    ext i j
    rw [gradeUnit_val, gradeUnit_val, diagonal_mul, mul_diagonal]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [deg hij, zero_mul, mul_zero]
  rw [sv, sv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, period, Matrix.mul_assoc _ fB, hi']
  simp_rw [Matrix.mul_assoc]
  rw [hg]
public def step (d : ℕ) (z : ℂ) : TMatrix (Fin 2) :=
  ofMatrix ![(d:ℤ)+1, 0] !![tatePeriod ^ (d+1), z; 0, 1] <| by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one] at hij
    · simp [zpow_add₀ tatePeriod_ne_zero, pow_succ]
    · omega
    · rfl
    · simp
lemma step_deg (d : ℕ) (z : ℂ) : (step d z).deg = ![(d:ℤ)+1, 0] := rfl
lemma step_P (d : ℕ) (z : ℂ) :
    (step d z).P.val = !![tatePeriod ^ (d+1), z; 0, 1] := rfl
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- Exponential.BasicExclusion
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Arith
public def BasicExclusion : Prop :=
  ∀ (σ : Scale) (β : qbar), β ≠ 0 → ∀ m : ℤ,
    Transcendental σ.S (σ.ι (Complex.exp β / tatePeriod ^ m))
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- Exponential.LogScaled
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Arith
public def LogAIScaled.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    ∀ σ : Scale, AlgebraicIndependent σ.S (σ.ι ∘ ℓ)
public def ExpOverLogScaled : Prop :=
  ∀ β : qbar, β ≠ 0 → ∀ σ : Scale,
    Transcendental ↥(σ.S ⊔ logField.map σ.ι) (σ.ι (Complex.exp β))
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- Exponential.Numerical.OverLog
section
section
namespace OAI.NumberTheory.Transcendence.Exponential
public def ExpOverLog : Prop :=
  ∀ β : qbar, β ≠ 0 → Transcendental logField (Complex.exp β)
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- Shared.PrimeLogs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Complex
variable {ι : Type*} {ℓ : ι → ℂ}
theorem linearIndependent_tatePeriod_iff :
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) ↔
    ∀ (n : ι → ℤ) (s : Finset ι), ∏ i ∈ s, exp (ℓ i) ^ n i = 1 → ∀ i ∈ s, n i = 0 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro h n s he i hi
    simp only [← exp_int_mul, ← exp_sum] at he
    obtain ⟨z,hz⟩ := exp_eq_one_iff.mp he
    exact linearIndependent_iff'.mp h (Finset.insertNone s) (fun o => o.elim (-z) n)
      (by simp [Finset.sum_insertNone, hz, tatePeriod]) (some i) (by simpa)
  intro h
  rw [linearIndependent_iff'']
  intro s n hns he
  have sub : s ⊆ Finset.insertNone (Finset.eraseNone s) := by
    rw [Finset.insertNone_eraseNone]
    exact Finset.subset_insert ..
  rw [Finset.sum_subset sub (by intro i _ hi; rw [hns i hi, zero_smul]),
    Finset.sum_insertNone] at he
  simp only [Option.elim_none, Option.elim_some, zsmul_eq_mul] at he
  have hz := h (fun i => n (some i)) (Finset.eraseNone s)
    (by simpa [exp_add, exp_sum, exp_int_mul] using congrArg exp he)
  rintro (_ | i)
  · rw [Finset.sum_eq_zero (by intro i hi; simp [hz i hi])] at he
    simpa using he
  by_cases hi : some i ∈ s
  · exact hz i (by simpa)
  exact hns _ hi
public def primeLog (p : Nat.Primes) : ℂ := ↑(Real.log (p.val : ℝ))
@[simp] theorem exp_primeLog (p : Nat.Primes) : exp (primeLog p) = p.val := by
  rw [primeLog, ← ofReal_exp, Real.exp_log (by exact_mod_cast p.prop.pos)]
  norm_cast
theorem primeLog_mem_logSpace (p : Nat.Primes) : primeLog p ∈ logSpace := by
  simp
private theorem vp_prod (p : Nat.Primes) (s : Finset ι) (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    padicValRat p (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat p (a i) := by
  classical
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (ha i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ha j), ih]
theorem prime_mult_independent (n : Nat.Primes → ℤ) (s : Finset Nat.Primes)
    (h : ∏ p ∈ s, (p.val : ℂ) ^ n p = 1) : ∀ p ∈ s, n p = 0 := by
  have h' : ∏ p ∈ s, (p.val : ℚ) ^ n p = 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  intro p hp
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  have := congrArg (padicValRat p.val) h'
  rw [vp_prod p s _ (fun q => zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero)),
    padicValRat.one] at this
  simp only [padicValRat.zpow] at this
  rw [Finset.sum_eq_single_of_mem p hp, padicValRat.self p.prop.one_lt, mul_one] at this
  · exact this
  · intro q _ hq
    let : Fact (Nat.Prime q.val) := ⟨q.prop⟩
    have ne : p.val ≠ q.val := mt Subtype.ext hq.symm
    simp [padicValNat_primes ne]
theorem linearIndependent_tatePeriod_primeLog :
    LinearIndependent ℚ (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) := by
  rw [linearIndependent_tatePeriod_iff]
  simp only [exp_primeLog]
  exact prime_mult_independent
end OAI.NumberTheory.Transcendence
end
end

-- Groups.RSys.RegularBlock
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {ι : Type} [DecidableEq ι]
theorem Regular.matrix_blockDiagonal' {d e : ι → Type} {X : Type} [Preaffine X]
    {A : ∀ i, X → Matrix (d i) (e i) ℂ} (h : ∀ i, Regular (A i)) :
    Regular (fun x => blockDiagonal' fun i => A i x) := by
  apply regular_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases eq_or_ne i j with rfl | hne
  · simp only [blockDiagonal'_apply_eq]
    exact (h _).matrix_apply ..
  · simp_rw [blockDiagonal'_apply_ne _ _ _ hne]
    exact regular_const
variable {d : ι → Type} [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
theorem regular_glBlock :
    Regular (glBlock (d := d) (R := ℂ)) := by
  apply regular_units_iff.mpr
  simp only [glBlock_val, glBlock_inv_val]
  exact ⟨.matrix_blockDiagonal' fun i => (regular_apply i).units_val,
    .matrix_blockDiagonal' fun i => (regular_apply i).inv.units_val⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Fields.Linear
section
noncomputable section
namespace AlgebraicIndependent
open Set OAI.NumberTheory.Transcendence Fields
variable {F E : Type*} [Field F] [Field E] [CharZero E] [Algebra F E]
    {ι ι' : Type*} {x : ι → E} {y : ι' → E}
theorem of_linearIndependent {K : Type*} [Field K] [Algebra K E] [Algebra K F]
    [IsScalarTower K F E]
    (h : AlgebraicIndependent F x) (hli : LinearIndependent K y)
    (hmem : ∀ i, y i ∈ Submodule.span K (range x)) :
    AlgebraicIndependent F y := by
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro z
  obtain ⟨g,hg⟩ := exists_linearMap hli z
  obtain ⟨d,hd⟩ := exists_derivation h (g ∘ x)
  refine ⟨d,fun i => ?_⟩
  rw [← hg i]
  apply LinearMap.eqOn_span (f := d.toLinearMap.restrictScalars K) _ (hmem i)
  rintro _ ⟨j,rfl⟩
  exact hd j
end AlgebraicIndependent
end
end

-- PadicLogarithms.LogData
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
public structure LogData (K : IntermediateField ℚ ℂ) (I : Type*) where
  alpha : I → qbar
  mem (i : I) : (alpha i : ℂ) ∈ K
  ell : I → ℂ
  exp_ell (i : I) : Complex.exp (ell i) = alpha i
namespace LogData
@[simp] theorem _simp_3355_exp_ell_1.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (self : OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.{_su0} K I) (i : I), Eq.{1} (Complex.exp (OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.ell.{_su0} self i)) ↑(OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha.{_su0} self i) := @_root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.exp_ell.{_su0}
variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)
theorem ell_mem_logSpace (i : I) : L.ell i ∈ logSpace := by
  rw [mem_logSpace, exp_ell]
  exact (L.alpha i).property
@[simp] theorem alpha_ne_zero (i : I) : L.alpha i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [L.exp_ell i, h]; rfl)
@[simp] theorem gal_alpha (σ : GK K) (i : I) : (σ : GQ) (L.alpha i) = L.alpha i :=
  (mem_GK K).mp σ.property _ (L.mem i)
public def root (n : ℕ) (i : I) : qbar :=
  ⟨Complex.exp (L.ell i / n), by
    rw [← mem_logSpace, div_eq_inv_mul]
    simpa [Rat.smul_def] using logSpace.smul_mem (n : ℚ)⁻¹ (L.ell_mem_logSpace i)⟩
theorem coe_root (n : ℕ) (i : I) :
    (L.root n i : ℂ) = Complex.exp (L.ell i / n) := rfl
@[simp] theorem root_ne_zero (n : ℕ) (i : I) : L.root n i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [← L.coe_root n i, h]; rfl)
@[simp] theorem root_pow (n : ℕ) [NeZero n] (i : I) :
    L.root n i ^ n = L.alpha i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ n = _
  rw [coe_root, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), exp_ell]
theorem root_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (i : I) :
    L.root n i ^ (n / m) = L.root m i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ (n / m) = _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne n) h
  rw [coe_root, coe_root, ← Complex.exp_nat_mul, Nat.cast_div h hm]
  congr 1
  field_simp
theorem exists_kum (n : ℕ) [NeZero n] (σ : GK K) (i : I) :
    ∃ a, (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  have h : ((σ : GQ) (L.root n i) / L.root n i) ^ n = 1 := by
    rw [div_pow, ← map_pow, root_pow, gal_alpha, div_self (L.alpha_ne_zero i)]
  obtain ⟨a, ha⟩ := exists_tateChar h
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ (L.root_ne_zero n i)]⟩
public def kum (n : ℕ) (σ : GK K) (i : I) : ZMod n :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (L.exists_kum n σ i).choose
@[simp] theorem kum_level_zero (σ : GK K) : L.kum 0 σ = 0 :=
  funext fun _ => dif_pos rfl
theorem gal_root (n : ℕ) (σ : GK K) (i : I) :
    (σ : GQ) (L.root n i) = L.root n i * tateChar n (L.kum n σ i) := by
  by_cases h : n = 0
  · subst n
    have h : L.root 0 i = 1 := Subtype.ext (by simp [coe_root])
    simp [h]
  have : NeZero n := ⟨h⟩
  rw [kum, dif_neg h]
  exact (L.exists_kum n σ i).choose_spec
theorem kum_eq_iff {n : ℕ} [NeZero n] (σ : GK K) (i : I) (a : ZMod n) :
    L.kum n σ i = a ↔ (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  rw [gal_root, mul_right_inj' (L.root_ne_zero n i), (injective_tateChar n).eq_iff]
@[simp] theorem kum_one (n : ℕ) : L.kum n 1 = 0 := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  exact funext fun i => (L.kum_eq_iff 1 i _).mpr (by simp)
theorem kum_mul (n : ℕ) (σ τ : GK K) :
    L.kum n (σ * τ) = L.kum n σ + (modCyc n σ).val • L.kum n τ := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff, Subgroup.coe_mul, AlgEquiv.mul_apply, gal_root, map_mul, gal_root,
      gal_tateChar, mul_assoc, Pi.add_apply, AddChar.map_add_eq_mul]
  rfl
theorem cast_kum {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) (i : I) :
    (L.kum n σ i).cast = L.kum m σ i := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  symm
  rw [kum_eq_iff, ← tateChar_pow_div h, ← L.root_pow_div h i,
      map_pow, gal_root, mul_pow]
theorem isLocallyConstant_kum [Finite I] (n : ℕ) : IsLocallyConstant (L.kum n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [(continuous_subtype_val.tendsto σ).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (L.root n i)) (σ : GQ))] with τ hτ
  exact (L.kum_eq_iff τ i _).mpr (hτ.trans (L.gal_root _ σ i))
public def zero (K : IntermediateField ℚ ℂ) (I : Type*) : LogData K I where
  alpha := 1
  mem _ := K.one_mem
  ell := 0
  exp_ell := by simp
variable (K I) in
@[simp] theorem zero_alpha : (zero K I).alpha = 1 := rfl
variable (K I) in
@[simp] theorem zero_ell : (zero K I).ell = 0 := rfl
variable (K I) in
@[simp] theorem zero_root (n : ℕ) : (zero K I).root n = 1 := by
  funext i
  exact Subtype.ext (by simp [coe_root])
variable (I) in
@[simp] theorem zero_kum (n : ℕ) (σ : GK K) : (zero K I).kum n σ = 0 := by
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff]
  simp
theorem exists_gal [NumberField K] [Fintype I]
    (hi : ∀ e : I → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0) :
    ∃ D > (0 : ℕ), ∃ E > (0 : ℕ),
      ∀ (n : ℕ), 0 < n → ∀ (b : I → ZMod n) (c : (ZMod n)ˣ),
        ∃ σ : GK K, L.kum n σ = D • b ∧ modCyc n σ = c ^ E := by
  have : IsAlgClosure (qPart K) qbar := ⟨inferInstance, inferInstance⟩
  let a : I → qPart K := fun i => ⟨_, L.mem i⟩
  have ha (i : I) : a i ≠ 0 := fun h => L.alpha_ne_zero i (congrArg Subtype.val h)
  have hi' : ∀ e : I → ℤ, ∏ i, a i ^ e i = 1 → e = 0 := by
    intro e he
    apply hi
    simpa only [map_prod, map_zpow₀, map_one] using! congrArg (qPart K).val he
  obtain ⟨D, hD, E, hE, h⟩ := Kummer.joint qbar a ha hi'
  refine ⟨D, hD, E, hE, fun n hn b c => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ, hσ'⟩ := h n hn (L.root n) (fun i => L.root_pow n i)
    (fun i => tateChar n (b i)) (fun i => tateChar_pow _) _ (ZMod.val_coe_unit_coprime c)
  have hs : σ.restrictScalars ℚ ∈ GK K := (mem_GK K).mpr fun x hx => σ.commutes ⟨x, hx⟩
  refine ⟨⟨_, hs⟩, funext fun i => ?_, ?_⟩
  · rw [kum_eq_iff, Pi.smul_apply, AddChar.map_nsmul_eq_pow]
    exact hσ i
  · apply Units.ext
    apply injective_tateChar
    rw [← gal_tateRoot]
    refine (hσ' _ (tateRoot_pow n)).trans ?_
    rw [← tateChar_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl
end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- Shared.LogSpan
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open IntermediateField Set
theorem exists_logBasis :
    ∃ (ι : Type) (_ : Nonempty ι) (x : Option ι → ℂ), x none = tatePeriod ∧
      LinearIndependent ℚ x ∧ Submodule.span ℚ (range x) = logSpace := by
  classical
  let v : Option Nat.Primes → ℂ := fun i => i.elim tatePeriod primeLog
  have hi : LinearIndependent ℚ v := linearIndependent_tatePeriod_primeLog
  have hv : range v ⊆ logSpace := by
    rintro _ ⟨(_|p),rfl⟩
    · exact two_pi_I_mem_logSpace
    · exact primeLog_mem_logSpace _
  have h := hi.linearIndepOn_id
  let u := h.extend hv
  let g : Option Nat.Primes → u := fun i => ⟨v i,h.subset_extend hv (mem_range_self _)⟩
  let e := Equiv.optionSubtypeNe (g none)
  have hu : LinearIndependent ℚ (Subtype.val : u → ℂ) := h.linearIndepOn_extend hv
  refine ⟨_,?_,Subtype.val ∘ e,rfl,hu.comp _ e.injective,?_⟩
  · refine ⟨g (some ⟨2,Nat.prime_two⟩),fun he => ?_⟩
    have hg : Function.Injective g := fun _ _ he' => hi.injective (congrArg Subtype.val he')
    cases hg he
  · rw [e.surjective.range_comp, Subtype.range_val]
    exact (h.span_extend_eq_span hv).trans (Submodule.span_eq _)
variable {s : Set ℂ}
theorem logField_eq_adjoin (h : Submodule.span ℚ s = logSpace) :
    logField = adjoin qbar s := by
  apply le_antisymm
  · apply logField_le.mpr
    have hle : logSpace ≤ ((adjoin qbar s).restrictScalars ℚ).toSubmodule := by
      rw [← h, Submodule.span_le]
      exact subset_adjoin qbar s
    exact fun _ hz => hle hz
  · refine adjoin_le_iff.mpr fun z hz => mem_logField ?_
    show z ∈ logSpace
    rw [← h]
    exact Submodule.subset_span hz
end OAI.NumberTheory.Transcendence
end
end

-- Exponential.Lens.Basic
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Groups Matrix
open scoped Kronecker
variable {m n R S : Type} [CommRing R] [CommRing S]
namespace Lens
public structure Pair (m R : Type) where
  N : Matrix m m R
  d : R
theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.ext {m R : Type} {x y : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R} : Eq.{1} x.N y.N → Eq.{1} x.d y.d → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.ext_iff {m R : Type} {x y : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R} : Eq.{1} x y ↔ Eq.{1} x.N y.N ∧ Eq.{1} x.d y.d := by cases x; cases y; simp
namespace Pair
public def map (f : R →+* S) (P : Pair m R) : Pair m S := ⟨P.N.map f, f P.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map_N : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map f P).N (Matrix.map.{0, 0, 0, 0} P.N ⇑f) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map_d : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map f P).d (f P.d) := by intros; rfl
public def sum (P : Pair m R) (Q : Pair n R) : Pair (m ⊕ n) R :=
  ⟨fromBlocks (Q.d • P.N) 0 0 (P.d • Q.N), P.d * Q.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.sum_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).N (Matrix.fromBlocks.{0, 0, 0, 0, 0} (HSMul.hSMul.{0, 0, 0} Q.d P.N) 0 0 (HSMul.hSMul.{0, 0, 0} P.d Q.N)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.sum_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
public def tens (P : Pair m R) (Q : Pair n R) : Pair (m × n) R :=
  ⟨P.N ⊗ₖ Q.N, P.d * Q.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.tens_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.tens_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).N (Matrix.kroneckerMap.{0, 0, 0, 0, 0, 0, 0} (fun x1 x2 => HMul.hMul.{0, 0, 0} x1 x2) P.N Q.N) := by intros; rfl
public def image [Fintype m] (P : Pair m R) (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    Pair n R :=
  ⟨f * P.N * s, b * P.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.image_N : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).N (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} f P.N) s) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.image_d : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).d (HMul.hMul.{0, 0, 0} b P.d) := by intros; rfl
@[simp]
lemma map_sum (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.sum Q).map f = (P.map f).sum (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _)
  ext (i|i) (j|j) <;> first | exact _root_.map_mul f _ _ | exact _root_.map_zero f
@[simp]
lemma map_tens (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.tens Q).map f = (P.map f).tens (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _); ext; exact _root_.map_mul f _ _
@[simp]
lemma map_image [Fintype m] (g : R →+* S) (P : Pair m R)
    (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    (P.image f s b).map g = (P.map g).image (f.map g) (s.map g) (g b) := by
  refine Pair.ext ?_ (_root_.map_mul g _ _)
  simp only [map_N, image_N, Matrix.map_mul]
variable [DecidableEq m] [DecidableEq n]
public def pure : Pair m R := ⟨1, 1⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure_N {m R : Type} [CommRing R] [DecidableEq m] : (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure (m := m) (R := R)).N = 1 := rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure_d {m R : Type} [CommRing R] [DecidableEq m] : (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure (m := m) (R := R)).d = 1 := rfl
@[simp]
lemma map_pure (f : R →+* S) :
    (pure (m := m)).map f = pure :=
  Pair.ext (Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)) (_root_.map_one f)
@[simp]
lemma sum_pure : (pure (m := m) (R := R)).sum (pure (m := n)) = pure := by
  apply Pair.ext <;> simp [fromBlocks_one]
@[simp]
lemma tens_pure : (pure (m := m) (R := R)).tens (pure (m := n)) = pure := by
  apply Pair.ext <;> simp
variable [Fintype m] [Fintype n]
public def dual (P : Pair m R) : Pair m R :=
  ⟨P.d • P.N.adjugateᵀ, P.N.det⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.dual_d : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} P.dual.d (Matrix.det.{0, 0} P.N) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.dual_N : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} P.dual.N (HSMul.hSMul.{0, 0, 0} P.d (Matrix.transpose.{0, 0, 0} (Matrix.adjugate.{0, 0} P.N))) := by intros; rfl
@[simp]
lemma dual_pure : (pure (m := m) (R := R)).dual = pure := by
  apply Pair.ext <;> simp
@[simp]
lemma map_dual (f : R →+* S) (P : Pair m R) : P.dual.map f = (P.map f).dual := by
  refine Pair.ext ?_ (f.map_det _)
  simp only [map_N, dual_N, map_d]
  rw [Matrix.map_smul' _ _ _ (_root_.map_mul f)]
  exact congrArg (fun x => f P.d • xᵀ) (f.map_adjugate _)
end Pair
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
public structure Along (g : GL m R) (c : R) (P P' : Pair m R) : Prop where
  N : P'.N = c • (g.val * P.N)
  d : P'.d = c * P.d
variable {P P' : Pair m R} {Q Q' : Pair n R}
variable {g : GL m R} {h : GL n R} {c c' : R}
lemma Along.rfl : Along 1 1 P P := ⟨by simp, by simp⟩
lemma Along.comp {P'' : Pair m R} {g' : GL m R}
    (a : Along g' c' P' P'') (b : Along g c P P') :
    Along (g' * g) (c' * c) P P'' where
  N := by rw [a.N, b.N, mul_smul_comm, Units.val_mul, mul_assoc, mul_smul]
  d := by rw [a.d, b.d, mul_assoc]
lemma Along.map (a : Along g c P P') (f : R →+* S) :
    Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    rfl
  d := by rw [Pair.map_d, a.d, _root_.map_mul]; rfl
lemma Along.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f)) : Along g c P P' where
  N := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    exact a.N
  d := hf (a.d.trans (_root_.map_mul f _ _).symm)
lemma Along.sum (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glSum (g, h)) (c * c') (P.sum Q) (P'.sum Q') where
  N := by
    simp only [Pair.sum_N, a.N, b.N, a.d, b.d, glSum_val, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, fromBlocks_smul, smul_zero, mul_smul_comm, smul_smul]
    rw [mul_comm (c' * _) c, ← mul_assoc, mul_right_comm c P.d]
  d := by rw [Pair.sum_d, a.d, b.d, Pair.sum_d, mul_mul_mul_comm]
lemma Along.tens (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glTens (g, h)) (c * c') (P.tens Q) (P'.tens Q') where
  N := by
    rw [Pair.tens_N, Pair.tens_N, a.N, b.N, glTens_val, ← mul_kronecker_mul,
        smul_kronecker, kronecker_smul, mul_smul]
  d := by rw [Pair.tens_d, a.d, b.d, Pair.tens_d, mul_mul_mul_comm]
lemma Along.image (a : Along g c P P') {f f' : Matrix n m R} (s : Matrix m n R) (b : R)
    (hf : f' * g.val = h.val * f) :
    Along h c (P.image f s b) (P'.image f' s b) where
  N := by
    rw [Pair.image_N, Pair.image_N, a.N, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hf, Matrix.mul_assoc h.val, Matrix.mul_assoc]
  d := by rw [Pair.image_d, Pair.image_d, a.d, mul_left_comm]
lemma Along.dual (a : Along g c P P') :
    Along (glDual g) (c • g.val).det P.dual P'.dual where
  N := by
    have : c • (c • g.val).adjugate = (c • g.val).det • (g⁻¹).val := by
      apply g.isUnit.mul_left_cancel
      rw [Matrix.mul_smul, ← Matrix.smul_mul, mul_adjugate, Matrix.mul_smul, Units.mul_inv]
    rw [Pair.dual_N, Pair.dual_N, a.d, a.N, ← Matrix.smul_mul,
      adjugate_mul_distrib, transpose_mul, mul_comm c P.d, mul_smul, ← Matrix.smul_mul,
      ← transpose_smul, this, transpose_smul, Matrix.smul_mul, smul_comm, Matrix.mul_smul]
    rfl
  d := by rw [Pair.dual_d, Pair.dual_d, a.N, ← Matrix.smul_mul, det_mul]
public structure Focused (P : Pair m R) : Prop where
  N : P.N = P.d • (1 : Matrix m m R)
  d : P.d ≠ 0
omit [Fintype m] in
lemma Focused.map (a : Focused P) (f : R →+* S) (hf : f P.d ≠ 0) : Focused (P.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f),
        Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
    rfl
  d := hf
lemma focused_iff : Focused P ↔ ∃ c : R, c ≠ 0 ∧ Along 1 c .pure P := by
  constructor
  · exact fun a => ⟨_, a.d, by simpa using a.N, by simp⟩
  rintro ⟨c, hc, a⟩
  have : P.d = c := by simpa using a.d
  subst c
  exact ⟨by simpa using a.N, hc⟩
variable [NoZeroDivisors R]
lemma Focused.sum (a : Focused P) (b : Focused Q) : Focused (P.sum Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glSum ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glSum
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.sum_pure] using a.sum b⟩
lemma Focused.tens (a : Focused P) (b : Focused Q) : Focused (P.tens Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glTens ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glTens
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.tens_pure] using a.tens b⟩
omit [Fintype n] in
lemma Focused.image (a : Focused P) {f : Matrix n m R} {s : Matrix m n R} {b : R}
    (hb : b ≠ 0) (hf : f * s = b • (1 : Matrix n n R)) :
    Focused (P.image f s b) where
  N := by
    rw [Pair.image_N, Pair.image_d, a.N, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hf, smul_smul, mul_comm]
  d := mul_ne_zero hb a.d
variable [Nontrivial R]
lemma det_smul_ne_zero (g : GL m R) (hc : c ≠ 0) : (c • g.val).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
lemma Focused.dual (a : Focused P) : Focused P.dual := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  exact ⟨_, det_smul_ne_zero (1 : GL m R) hc, by simpa using a.dual⟩
end Lens
namespace Lens
open MvPolynomial
variable {u v : Type} {K : IntermediateField ℚ ℂ} {I : Type*}
public def beval (x : u → R) : MvPolynomial u ℤ →+* R := eval₂Hom (Int.castRingHom _) x
public def reval (K : IntermediateField ℚ ℂ) (x : u → ℂ) :
    MvPolynomial u K →+* ℂ := eval₂Hom (algebraMap K ℂ) x
lemma Pair.map_beval (P : Pair m (MvPolynomial u ℤ)) (f : R →+* S) (x : u → R) :
    (P.map (beval x)).map f = P.map (beval (f ∘ x)) := by
  change P.map (f.comp (beval x)) = _
  congr 1
  ext <;> simp [beval]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v]
public structure LensAt (Y : RSys K I u) (A : RSys K I m) (a : u → ℤ) where
  B : Pair m (MvPolynomial u ℤ)
  R : Pair m (MvPolynomial u K)
  focus : Focused (B.map (beval a))
  alongP : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along A.P c (B.map (beval x))
    (R.map (reval K (Y.P.val *ᵥ x)))
  alongT (i : I) : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along (A.T i) c (B.map (beval x))
    (B.map (beval ((Y.T i).val *ᵥ x)))
variable {Y : RSys K I u} {A : RSys K I m} {A' : RSys K I n} {a : u → ℤ}
namespace LensAt
public def unit (Y : RSys K I u) (a : u → ℤ) : LensAt Y (RSys.unit K I) a where
  B := .pure
  R := .pure
  focus := by rw [Pair.map_pure, focused_iff]; exact ⟨_, one_ne_zero, .rfl⟩
  alongP := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
  alongT _ := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
public def sum (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.sum A') a where
  B := L.B.sum L'.B
  R := L.R.sum L'.R
  focus := by rw [Pair.map_sum]; exact L.focus.sum L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
public def tens (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.tens A') a where
  B := L.B.tens L'.B
  R := L.R.tens L'.R
  focus := by rw [Pair.map_tens]; exact L.focus.tens L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
public def dual (L : LensAt Y A a) : LensAt Y A.dual a where
  B := L.B.dual
  R := L.R.dual
  focus := by rw [Pair.map_dual]; exact L.focus.dual
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero A.P hc, fun x => (h x).dual⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero (A.T i) hc, fun x => (h x).dual⟩
omit [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v] in
private lemma map_rename {T S : Type} [CommRing T] [CommRing S]
    (P : Pair m (MvPolynomial u T)) (f : u → v) (g : T →+* S) (x : v → S) :
    (P.map (rename f).toRingHom).map (eval₂Hom g x) =
      P.map (eval₂Hom g (x ∘ f)) := by
  change P.map ((eval₂Hom g x).comp (rename f).toRingHom) = _
  congr 1
  ext <;> simp
public def enlarge (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) (f : u → v)
    (ha : b ∘ f = a)
    (hP : ∀ x, (Z.P.val *ᵥ x) ∘ f = Y.P.val *ᵥ (x ∘ f))
    (hT : ∀ i x, ((Z.T i).val *ᵥ x) ∘ f = (Y.T i).val *ᵥ (x ∘ f)) :
    LensAt Z A b where
  B := L.B.map (rename f).toRingHom
  R := L.R.map (rename f).toRingHom
  focus := by rw [beval, map_rename, ha]; exact L.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [beval, reval, map_rename, hP]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [beval, map_rename, hT]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
private lemma glSum_mulVec (g : GL u ℂ) (h : GL v ℂ) (x : u ⊕ v → ℂ) :
    (glSum (g, h)).val *ᵥ x =
      Sum.elim (g.val *ᵥ (x ∘ Sum.inl)) (h.val *ᵥ (x ∘ Sum.inr)) := by
  rw [glSum_val, ← fromBlocks_mulVec_sumElim_diag]
  congr 1
  funext i
  cases i <;> rfl
public def inl (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Y.sum Z) A (Sum.elim a b) :=
  enlarge L _ _ Sum.inl rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
public def inr (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Z.sum Y) A (Sum.elim b a) :=
  enlarge L _ _ Sum.inr rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
end LensAt
end Lens
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- Groups.Hodge.Defs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
public abbrev HT := ℂˣ × ℂˣ
public def hodgeChar (i : ℤ × ℤ) : HT →* ℂ where
  toFun t := (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2
  map_one' := by simp
  map_mul' t s := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
    exact mul_mul_mul_comm ..
lemma hodgeChar_apply (i : ℤ × ℤ) (t : HT) :
    hodgeChar i t = (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2 := rfl
lemma hodgeChar_add (i j : ℤ × ℤ) (t : HT) :
    hodgeChar (i + j) t = hodgeChar i t * hodgeChar j t := by
  simp only [hodgeChar_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ (Units.ne_zero _)]
  exact mul_mul_mul_comm ..
section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
public def conjSub : Submodule ℂ V ≃o Submodule ℂ V :=
  (Submodule.orderIsoMapComap (starLinearEquiv ℂ)).symm
@[simp]
lemma mem_conjSub (S : Submodule ℂ V) (x : V) : x ∈ conjSub S ↔ star x ∈ S := Iff.rfl
@[simp]
lemma conjSub_conjSub (S : Submodule ℂ V) : conjSub (conjSub S) = S := by
  ext
  simp
lemma map_star_eq (S : Submodule ℂ V) :
    S.map (starLinearEquiv ℂ).toLinearMap = conjSub S := by
  change conjSub.symm S = _
  rw [OrderIso.symm_apply_eq, conjSub_conjSub]
end
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public structure MHS (n : Type) [DecidableEq n] [Fintype n] where
  W : ℤ → Submodule ℂ (n → ℂ)
  F : ℤ → Submodule ℂ (n → ℂ)
  defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (W w))
  opposed : IsOpposed W F (fun q => conjSub (F q))
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext_iff {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n} : Eq.{1} x y ↔ Eq.{1} x.W y.W ∧ Eq.{1} x.F y.F := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n} : Eq.{1} x.W y.W → Eq.{1} x.F y.F → Eq.{1} x y := by cases x; cases y; intros; simp_all
public structure MHS.IsHom (M : MHS n) (N : MHS m) (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  map_W (w : ℤ) : (M.W w).map f.mulVecLin ≤ N.W w
  map_F (p : ℤ) : (M.F p).map f.mulVecLin ≤ N.F p
public structure MHS.IsSub (M : MHS n) (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  opposed : IsOpposed (fun w => (M.W w).comap S.subtype)
    (fun p => (M.F p).comap S.subtype) (fun q => (conjSub (M.F q)).comap S.subtype)
public def MHS.IsHodge (M : MHS n) (v : n → ℂ) : Prop :=
  IsRationalPoint ℚ v ∧ v ∈ M.W 0 ∧ v ∈ M.F 0
public def hodgeSpace (T : HT → GL n ℂ) (i : ℤ × ℤ) : Submodule ℂ (n → ℂ) :=
  ⨅ t, Module.End.eigenspace (T t).val.mulVecLin (hodgeChar i t)
lemma mem_hodgeSpace {T : HT → GL n ℂ} {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ hodgeSpace T i ↔ ∀ t, (T t).val *ᵥ v = hodgeChar i t • v :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => Module.End.mem_eigenspace_iff)
public def hodgeAction (W F : ℤ → Submodule ℂ (n → ℂ)) : HT →* GL n ℂ :=
  Classical.epsilon fun T => ∀ i,
    delignePiece W F (fun q => conjSub (F q)) i ≤ hodgeSpace T i
namespace MHS
variable (M : MHS n)
public def piece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  delignePiece M.W M.F (fun q => conjSub (M.F q))
public def action : HT →* GL n ℂ := hodgeAction M.W M.F
public def mu : ℂˣ →* GL n ℂ :=
  M.action.comp (MonoidHom.inl _ _)
lemma mu_apply (z : ℂˣ) : M.mu z = M.action (z,1) := rfl
public def mt : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range M.action)
lemma action_mem_mt (t : HT) : M.action t ∈ M.mt :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self t)
lemma zClosed_mt : ZClosed (SetLike.coe M.mt) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe M.mt) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (h : ∀ t, M.action t ∈ G) :
    M.mt ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
public def sys : RSys ⊤ HT n where
  P := 1
  T := M.action
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_P : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{0} M.sys) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_T : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n) (a : OAI.NumberTheory.Transcendence.Groups.HT), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{0} M.sys a) (M.action a) := by intros; rfl
end MHS
public abbrev HSys (n : Type) [DecidableEq n] [Fintype n] :=
  RSys qbar HT n
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (h : HT → I)
public structure HasMHS (M : MHS n) : Prop where
  act (t : HT) : X.T (h t) = M.action t
  defined (p : ℤ) : DefinedOver K (SetLike.coe (X.dRSub (M.F p)))
public def IsMHS : Prop := ∃ M, X.HasMHS h M
variable {X h} in
lemma HasMHS.isMHS {M : MHS n} (hM : X.HasMHS h M) : X.IsMHS h := ⟨M, hM⟩
public def hodgePiece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  hodgeSpace (fun t => X.T (h t))
public def W (w : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : i.1 + i.2 ≤ w, X.hodgePiece h i
public def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : p ≤ i.1, X.hodgePiece h i
public def FdR (p : ℤ) : Submodule ℂ (n → ℂ) :=
  X.dRSub (X.F h p)
public def mt : Subgroup (GL n ℂ) :=
  (X.restrict ⊤ h).group
variable {X h}
lemma mem_hodgePiece {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ X.hodgePiece h i ↔ ∀ t, (X.T (h t)).val *ᵥ v = hodgeChar i t • v :=
  mem_hodgeSpace
variable (X h)
lemma hodgePiece_le_W (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.W h (i.1 + i.2) :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma hodgePiece_le_F (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.F h i.1 :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma mono_W : Monotone (X.W h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (le_trans hi hle) le_rfl
lemma anti_F : Antitone (X.F h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (hle.trans hi) le_rfl
lemma anti_FdR : Antitone (X.FdR h) :=
  fun _ _ hle => Submodule.map_mono (X.anti_F h hle)
lemma T_mem_mt (t : HT) : X.T (h t) ∈ X.mt h :=
  (X.restrict ⊤ h).T_mem_group t
lemma zClosed_mt : ZClosed (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).zClosed_group
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).definedOver_group
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (ha : ∀ t, X.T (h t) ∈ G) :
    X.mt h ≤ G := by
  refine (X.restrict ⊤ h).group_le hG hQ ha (fun σ hσ => ?_)
  have : σ = .refl _ := RingEquiv.ext fun z => hσ ⟨z, trivial⟩
  rw [jump, this, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma mt_le_group : X.mt h ≤ X.group :=
  X.mt_minimal h X.zClosed_group X.definedOver_group (fun _ => X.T_mem_group _)
variable {X h}
lemma HasMHS.mt_eq {M : MHS n} (hM : X.HasMHS h M) :
    X.mt h = M.mt := by
  apply le_antisymm
  · apply X.mt_minimal h M.zClosed_mt M.definedOver_mt
    intro t
    rw [hM.act]
    exact M.action_mem_mt t
  · apply M.mt_minimal (X.zClosed_mt h) (X.definedOver_mt h)
    intro t
    rw [← hM.act]
    exact X.T_mem_mt h t
variable {Y : RSys K I m} {f : Matrix m n ℂ}
lemma IsHom.map_hodgePiece_le (hf : X.IsHom Y f) (h : HT → I) (i : ℤ × ℤ) :
    (X.hodgePiece h i).map f.mulVecLin ≤ Y.hodgePiece h i := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  refine mem_hodgePiece.mpr fun t => ?_
  change _ *ᵥ (f *ᵥ v) = _ • (f *ᵥ v)
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, mem_hodgePiece.mp hv, mulVec_smul]
lemma IsHom.map_W_le (hf : X.IsHom Y f) (h : HT → I) (w : ℤ) :
    (X.W h w).map f.mulVecLin ≤ Y.W h w := by
  simp only [W, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
lemma IsHom.map_F_le (hf : X.IsHom Y f) (h : HT → I) (p : ℤ) :
    (X.F h p).map f.mulVecLin ≤ Y.F h p := by
  simp only [F, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.GoursatDefs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
public def Principal (X : RSys K I n) : Pred K I :=
  fun _ _ _ Y => Y.GeneratedBy X
public def Pred.SinglyGenerated (p : Pred K I) : Prop :=
  ∃ (n : FI) (X : RSys K I n), p = X.Principal
theorem singlyGenerated_principal (X : RSys K I n) : Pred.SinglyGenerated X.Principal :=
  ⟨.of n, X, rfl⟩
universe u
public class Goursat : Prop where
  criterion {K : IntermediateField ℚ ℂ} {I : Type u} {n m : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (X : RSys K I n) (Y : RSys K I m) (a b) :
    glSum (a, b) ∈ (X.sum Y).group ↔
      ∀ ⦃r : Type⦄ [DecidableEq r] [Fintype r] ⦃Z : RSys K I r⦄,
        Z.GeneratedBy X → Z.GeneratedBy Y →
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  criterion_single {K : IntermediateField ℚ ℂ} {I : Type u} {n m r : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq r] [Fintype r]
      {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I r} :
    X.Principal ⊓ Y.Principal = Z.Principal → ∀ {a b},
      glSum (a, b) ∈ (X.sum Y).group ↔
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  singly_generated {K : IntermediateField ℚ ℂ} {I : Type u} {p q : Pred K I} :
    p.TensorClosed → q.SinglyGenerated → p ≤ q → p.SinglyGenerated
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- Groups.RSys.Period
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section
variable (K : Type*) [CommRing K] {Ω : Type*} [CommRing Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
public def matrixAlg (p : GL n Ω) : Subalgebra K Ω :=
  Algebra.adjoin K (Set.range (fun i : n × n => p i.1 i.2) ∪
    Set.range (fun i : n × n => (p⁻¹) i.1 i.2))
variable {K} {p : GL n Ω} {A : Subalgebra K Ω}
theorem matrixAlg_le_iff :
    matrixAlg K p ≤ A ↔ (∀ i j, p i j ∈ A) ∧ (∀ i j, (p⁻¹) i j ∈ A) := by
  simp [matrixAlg, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff]
variable (K) (p)
theorem matrixAlg_mem (i j : n) : p i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).1 _ _
theorem matrixAlg_inv_mem (i j : n) : (p⁻¹) i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).2 _ _
@[simp]
theorem matrixAlg_inv : matrixAlg K p⁻¹ = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff, inv_inv, and_comm]
@[simp]
theorem matrixAlg_one : matrixAlg K (1 : GL n Ω) = ⊥ := by
  apply bot_unique
  rw [matrixAlg_le_iff, inv_one, and_self]
  intro i j
  change (1 : Matrix n n Ω) i j ∈ _
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
variable {K p}
public def overAlg (hp : matrixAlg K p ≤ A) : GL n A where
  val := of fun i j => ⟨p i j, hp (matrixAlg_mem K p i j)⟩
  inv := of fun i j => ⟨(p⁻¹) i j, hp (matrixAlg_inv_mem K p i j)⟩
  val_inv := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.mul_inv
  inv_val := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.inv_mul
@[simp]
theorem map_overAlg (hp : matrixAlg K p ≤ A) :
    GeneralLinearGroup.map A.val.toRingHom (overAlg hp) = p :=
  Units.ext rfl
theorem matrixAlg_le_iff_mem_range :
    matrixAlg K p ≤ A ↔ p ∈ (GeneralLinearGroup.map A.val.toRingHom).range := by
  refine ⟨fun h => ⟨_, map_overAlg h⟩, ?_⟩
  rintro ⟨q,rfl⟩
  rw [matrixAlg_le_iff, ← map_inv]
  exact ⟨fun i j => (q i j).2, fun i j => ((q⁻¹) i j).2⟩
theorem matrixAlg_mul_le {q : GL n Ω} (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (p * q) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
variable (K) (p)
@[simp]
theorem matrixAlg_glSum (q : GL m Ω) :
    matrixAlg K (glSum (p, q)) = matrixAlg K p ⊔ matrixAlg K q := by
  apply eq_of_forall_ge_iff
  intro A
  rw [sup_le_iff]
  constructor
  · simp only [matrixAlg_le_iff]
    rintro ⟨h,k⟩
    exact ⟨⟨fun i j => h (.inl i) (.inl j), fun i j => k (.inl i) (.inl j)⟩,
      ⟨fun i j => h (.inr i) (.inr j), fun i j => k (.inr i) (.inr j)⟩⟩
  · simp only [matrixAlg_le_iff_mem_range]
    rintro ⟨⟨x,rfl⟩, ⟨y,rfl⟩⟩
    exact ⟨_, map_glSum _ x y⟩
@[simp]
theorem matrixAlg_glDual : matrixAlg K (glDual p) = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff]
  exact ⟨fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩,
    fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩⟩
variable {K p}
theorem matrixAlg_glTens_le {q : GL m Ω}
    (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (glTens (p, q)) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  exact ⟨_, map_glTens _ x y⟩
end
section
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
theorem matrixAlg_le_toSubalgebra {p : GL n Ω} {F : IntermediateField K Ω} :
    matrixAlg K p ≤ F.toSubalgebra ↔ matrixField K p ≤ F := by
  rw [matrixAlg_le_iff_mem_range, matrixField_le_iff_mem_range]
  rfl
theorem matrixField_le_of_matrixAlg_le {p : GL n Ω} {q : GL m Ω}
    (h : matrixAlg K p ≤ matrixAlg K q) : matrixField K p ≤ matrixField K q :=
  matrixAlg_le_toSubalgebra.mp (h.trans (matrixAlg_le_toSubalgebra.mpr le_rfl))
variable (K)
theorem adjoin_matrixAlg (p : GL n Ω) :
    IntermediateField.adjoin K (matrixAlg K p : Set Ω) = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [IntermediateField.adjoin_le_iff, ← matrixAlg_le_toSubalgebra]
  rfl
@[simp]
theorem matrixField_glSum (p : GL n Ω) (q : GL m Ω) :
    matrixField K (glSum (p, q)) = matrixField K p ⊔ matrixField K q := by
  apply eq_of_forall_ge_iff
  intro F
  rw [← matrixAlg_le_toSubalgebra, matrixAlg_glSum, sup_le_iff, sup_le_iff,
    matrixAlg_le_toSubalgebra, matrixAlg_le_toSubalgebra]
@[simp]
theorem matrixField_glDual (p : GL n Ω) :
    matrixField K (glDual p) = matrixField K p := by
  rw [← adjoin_matrixAlg, matrixAlg_glDual, adjoin_matrixAlg]
end
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
section morphism
variable {l m n : Type} {A : Subalgebra K ℂ}
private theorem entries_mul [Fintype m] {f : Matrix l m ℂ} {g : Matrix m n ℂ}
    (hf : ∀ i j, f i j ∈ A) (hg : ∀ i j, g i j ∈ A) :
    ∀ i j, (f * g) i j ∈ A := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (hf _ _) (hg _ _)
private theorem entries_mem {f : Matrix m n ℂ}
    (h : IsRationalPoint K f) (i j) : f i j ∈ A := by
  obtain ⟨z,hz⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  rw [← hz]
  exact A.algebraMap_mem _
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ}
private theorem cmp_fwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f := by
  rw [dR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
private theorem cmp_bwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f := by
  rw [dR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
private theorem cmp_vec (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    (X.dR Y f).mulVec = glLinear Y.P ∘ f.mulVec ∘ glLinear X.P⁻¹ := by
  funext v
  simp only [Function.comp_apply, glLinear_apply, mulVec_mulVec, dR, Matrix.mul_assoc]
theorem IsHom.matrixAlg_le_of_injective (h : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : matrixAlg K X.P ≤ matrixAlg K Y.P := by
  have hg : Function.Injective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).injective.comp (hi.comp (glLinear _).injective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_leftInverse hg
    change ∀ i j, X.P.val i j ∈ _
    rw [← Matrix.one_mul X.P.val, ← eu, Matrix.mul_assoc, cmp_fwd]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_mem _ _) (entries_mem hf))
  · obtain ⟨u,hu,eu⟩ := hf.exists_leftInverse hi
    change ∀ i j, (X.P⁻¹).val i j ∈ _
    rw [← Matrix.one_mul (X.P⁻¹).val, ← eu, Matrix.mul_assoc, cmp_bwd X Y]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_inv_mem _ _) (entries_mem h.rat_dR))
theorem IsHom.matrixAlg_le_of_surjective (h : X.IsHom Y f)
    (hi : Function.Surjective f.mulVec) : matrixAlg K Y.P ≤ matrixAlg K X.P := by
  have hg : Function.Surjective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).surjective.comp (hi.comp (glLinear _).surjective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := hf.exists_rightInverse hi
    change ∀ i j, Y.P.val i j ∈ _
    rw [← Matrix.mul_one Y.P.val, ← eu, ← Matrix.mul_assoc, ← cmp_fwd X]
    exact entries_mul (entries_mul (entries_mem h.rat_dR) (matrixAlg_mem _ _)) (entries_mem hu)
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_rightInverse hg
    change ∀ i j, (Y.P⁻¹).val i j ∈ _
    rw [← Matrix.mul_one (Y.P⁻¹).val, ← eu, ← Matrix.mul_assoc, ← cmp_bwd]
    exact entries_mul (entries_mul (entries_mem hf) (matrixAlg_inv_mem _ _)) (entries_mem hu)
theorem IsHom.matrixAlg_eq (h : X.IsHom Y f) (hi : Function.Bijective f.mulVec) :
    matrixAlg K X.P = matrixAlg K Y.P :=
  le_antisymm (h.matrixAlg_le_of_injective hi.1) (h.matrixAlg_le_of_surjective hi.2)
theorem Subquotient.matrixAlg_le (h : X.Subquotient Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P := by
  obtain ⟨_,_,_,_, hi, hinj, hp, hsurj⟩ := h
  exact (hp.matrixAlg_le_of_surjective hsurj).trans (hi.matrixAlg_le_of_injective hinj)
theorem Subquotient.matrixField_le (h : X.Subquotient Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
theorem tensorClosed_matrixAlg_le (A : Subalgebra K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixAlg K X.P ≤ A) where
  unit := by change matrixAlg K 1 ≤ A; simp
  sum := by
    rintro a b _ _ _ _ X Y hx hy
    change matrixAlg K (glSum _) ≤ A
    rw [matrixAlg_glSum]
    exact sup_le hx hy
  tens := fun _ _ _ _ _ _ _ _ hx hy => matrixAlg_glTens_le hx hy
  dual := by
    intro a _ _ X hx
    change matrixAlg K (glDual _) ≤ A
    rwa [matrixAlg_glDual]
  subquotient := fun _ _ _ _ _ _ _ _ hx h => h.matrixAlg_le.trans hx
theorem GeneratedBy.matrixAlg_le (h : X.GeneratedBy Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P :=
  (tensorClosed_matrixAlg_le _).generatedBy le_rfl h
theorem GeneratedBy.matrixField_le (h : X.GeneratedBy Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
end morphism
theorem tensorClosed_matrixField_le (F : IntermediateField K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixField K X.P ≤ F) := by
  simp_rw [← matrixAlg_le_toSubalgebra]
  exact tensorClosed_matrixAlg_le _
namespace Pred
public def periodRing (p : Pred K I) : Subalgebra K ℂ :=
  ⨆ (n : FI) (X : RSys K I n) (_ : p X), matrixAlg K X.P
theorem periodRing_le_iff {p : Pred K I} {A : Subalgebra K ℂ} :
    periodRing p ≤ A ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixAlg K X.P ≤ A := by
  simp only [periodRing, iSup_le_iff]
  exact ⟨fun h n _ _ X => h (.of n) X, fun h _ _ hx => h hx⟩
variable {p q : Pred K I} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}
theorem matrixAlg_le_periodRing (h : p X) :
    matrixAlg K X.P ≤ periodRing p :=
  periodRing_le_iff.mp le_rfl h
theorem mem_periodRing (h : p X) (i j) : X.P i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_mem K X.P i j)
theorem inv_mem_periodRing (h : p X) (i j) : (X.P⁻¹) i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_inv_mem K X.P i j)
theorem periodRing_mono (h : p ≤ q) : periodRing p ≤ periodRing q :=
  periodRing_le_iff.mpr fun _ _ _ _ hx => matrixAlg_le_periodRing (h _ _ _ _ hx)
@[simp]
theorem periodRing_generate (p : Pred K I) :
    periodRing (Generate p) = periodRing p := by
  refine le_antisymm ?_ (periodRing_mono (le_generate p))
  rw [periodRing_le_iff]
  have h := generate_le (p := p) (fun _ _ _ _ hx => matrixAlg_le_periodRing hx)
    (tensorClosed_matrixAlg_le (periodRing p))
  exact h
theorem periodRing_eq_adjoin
    (h : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → p X.dual) :
    periodRing p = Algebra.adjoin K {z | ∃ (n : FI) (X : RSys K I n), p X ∧ ∃ i j, X.P i j = z} := by
  apply le_antisymm
  · rw [periodRing_le_iff]
    intro n _ _ X hx
    rw [matrixAlg_le_iff]
    exact ⟨fun i j => Algebra.subset_adjoin ⟨.of n, X, hx, i, j, rfl⟩,
      fun i j => Algebra.subset_adjoin ⟨.of n, X.dual, h hx, j, i, rfl⟩⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_,_,hx,i,j,rfl⟩
    exact mem_periodRing hx i j
public def periodField (p : Pred K I) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (periodRing p : Set ℂ)
theorem periodRing_le_periodField (p : Pred K I) :
    periodRing p ≤ (periodField p).toSubalgebra :=
  IntermediateField.subset_adjoin K _
theorem periodField_le_iff {F : IntermediateField K ℂ} :
    periodField p ≤ F ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixField K X.P ≤ F := by
  rw [periodField, IntermediateField.adjoin_le_iff]
  change periodRing p ≤ F.toSubalgebra ↔ _
  simp only [periodRing_le_iff, matrixAlg_le_toSubalgebra]
theorem matrixField_le_periodField (h : p X) :
    matrixField K X.P ≤ periodField p :=
  periodField_le_iff.mp le_rfl h
theorem mem_periodField (h : p X) (i j) : X.P i j ∈ periodField p :=
  periodRing_le_periodField p (mem_periodRing h i j)
theorem periodField_mono (h : p ≤ q) : periodField p ≤ periodField q :=
  IntermediateField.adjoin.mono _ _ _ (periodRing_mono h)
@[simp]
theorem periodField_generate (p : Pred K I) :
    periodField (Generate p) = periodField p := by
  rw [periodField, periodRing_generate, periodField]
theorem TensorClosed.capture_periodField
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodField p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixField K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixField K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodField p ≤ iSup f :=
    periodField_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [IntermediateField.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
theorem TensorClosed.capture_periodRing
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodRing p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixAlg K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixAlg K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodRing p ≤ iSup f :=
    periodRing_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [Subalgebra.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
end Pred
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.Restrict
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence.Groups
variable {K L : IntermediateField ℚ ℂ}
section
variable {X : Type} [HasSigma X]
lemma Fixes.weaken {σ : GalC} (h : Fixes σ L) (hKL : K ≤ L) : Fixes σ K :=
  fun x => h ⟨_, hKL x.prop⟩
lemma fixes_top_iff {σ : GalC} :
    Fixes σ (⊤ : IntermediateField ℚ ℂ) ↔ σ = .refl ℂ :=
  ⟨fun h => RingEquiv.ext (fun x => h ⟨x, trivial⟩), by rintro rfl x; rfl⟩
lemma IsRationalPoint.weaken {x : X} (h : IsRationalPoint K x) (hKL : K ≤ L) :
    IsRationalPoint L x :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma DefinedOver.weaken {s : Set X} (h : DefinedOver K s) (hKL : K ≤ L) :
    DefinedOver L s :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma isRationalPoint_top (x : X) :
    IsRationalPoint (⊤ : IntermediateField ℚ ℂ) x := by
  intro σ hσ
  rw [fixes_top_iff.mp hσ, twist_refl]
lemma definedOver_top (s : Set X) :
    DefinedOver (⊤ : IntermediateField ℚ ℂ) s := by
  intro σ hσ x hx
  rwa [fixes_top_iff.mp hσ, twist_refl]
end
namespace RSys
variable {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
lemma IsHom.restrict {f : Matrix m n ℂ} (h : X.IsHom Y f)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsHom (Y.restrict L r) f where
  rat := h.rat
  rat_dR := h.rat_dR.weaken hKL
  comm j := h.comm (r j)
lemma IsSub.restrict {S : Submodule ℂ (n → ℂ)} (h : X.IsSub S)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsSub S where
  defined := h.defined
  defined_dR := h.defined_dR.weaken hKL
  stable j := h.stable (r j)
lemma Subquotient.restrict (h : X.Subquotient Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).Subquotient (Y.restrict L r) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  exact ⟨u, Z.restrict L r, i, p, hi.restrict hKL r, hi', hp.restrict hKL r, hp'⟩
lemma GeneratedBy.restrict (h : X.GeneratedBy Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).GeneratedBy (Y.restrict L r) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.restrict hKL r⟩
section
variable (X Y L) (r : J → I)
lemma restrict_trivialSys :
    (trivialSys K I n).restrict L r = trivialSys L J n := rfl
lemma restrict_unit :
    (unit K I).restrict L r = unit L J := rfl
lemma restrict_sum :
    (X.sum Y).restrict L r = (X.restrict L r).sum (Y.restrict L r) := rfl
lemma restrict_tens :
    (X.tens Y).restrict L r = (X.restrict L r).tens (Y.restrict L r) := rfl
lemma restrict_dual :
    X.dual.restrict L r = (X.restrict L r).dual := rfl
lemma restrict_eval (e : TensorExpr) :
    (X.eval e).restrict L r = (X.restrict L r).eval e := rfl
lemma restrict_reindex (e : n ≃ m) :
    (X.reindex e).restrict L r = (X.restrict L r).reindex e := rfl
lemma restrict_changeFrames (b d) :
    (X.changeFrames b d).restrict L r = (X.restrict L r).changeFrames b d := rfl
lemma restrict_dR (f : Matrix m n ℂ) :
    (X.restrict L r).dR (Y.restrict L r) f = X.dR Y f := rfl
lemma restrict_dRSub (S : Submodule ℂ (n → ℂ)) :
    (X.restrict L r).dRSub S = X.dRSub S := rfl
@[simp]
lemma restrict_jump (σ : GalC) :
    (X.restrict L r).jump σ = X.jump σ := rfl
lemma restrict_restrict (M : IntermediateField ℚ ℂ) {J' : Type*} (r' : J' → J) :
    (X.restrict L r).restrict M r' = X.restrict M (r ∘ r') := rfl
lemma restrict_id :
    X.restrict K id = X := rfl
end
lemma Pred.TensorClosed.pre_restrict {p : Pred L J} (h : p.TensorClosed)
    (hKL : K ≤ L) (r : J → I) :
    Pred.TensorClosed (K := K) (fun {_} _ _ X => p (X.restrict L r)) where
  unit := h.unit
  sum {_ _} _ _ _ _ {_ _} ha hb := h.sum ha hb
  tens {_ _} _ _ _ _ {_ _} ha hb := h.tens ha hb
  dual {_} _ _ {_} ha := h.dual ha
  subquotient {_ _} _ _ _ _ {_ _} hb hsub := h.subquotient hb (hsub.restrict hKL r)
lemma Pred.Generate.restrict {p : Pred K I} {q : Pred L J} (h : p.Generate X)
    (hKL : K ≤ L) (r : J → I)
    (hp : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃A : RSys K I n⦄,
      p A → q.Generate (A.restrict L r)) :
    q.Generate (X.restrict L r) :=
  generate_le (fun _ _ _ _ ha => hp ha) (q.tensorClosed_generate.pre_restrict hKL r) _ _ _ _ h
variable (X)
lemma group_restrict_le (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).group ≤ X.group :=
  (X.restrict L r).group_le X.zClosed_group X.definedOver_group
    (fun j => X.T_mem_group (r j))
    (fun _ hσ => X.jump_mem_group (hσ.weaken hKL))
lemma torsor_restrict_subset (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).torsor ⊆ X.torsor :=
  fun _ h => X.group_restrict_le hKL r h
section Top
variable (X : RSys ⊤ I n) (Y : RSys ⊤ I m)
lemma isHom_top_iff (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.T i).val = (Y.T i).val * f :=
  ⟨fun h => ⟨h.rat, h.comm⟩,
   fun h => ⟨h.1, isRationalPoint_top _, h.2⟩⟩
lemma isSub_top_iff (S : Submodule ℂ (n → ℂ)) :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧
      ∀ i, MatStable (X.T i).val S :=
  ⟨fun h => ⟨h.defined, h.stable⟩,
   fun h => ⟨h.1, definedOver_top _, h.2⟩⟩
lemma group_top_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) :
    X.group ≤ G := by
  refine X.group_le hG hQ hT (fun σ hσ => ?_)
  rw [fixes_top_iff.mp hσ, jump, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma group_top_eq :
    X.group = zSubgroupClosureOver ℚ (Set.range X.T) :=
  le_antisymm
    (X.group_top_le (zClosed_zSubgroupClosureOver ..)
      (definedOver_zSubgroupClosureOver _ _)
      (fun i => subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)))
    (zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr X.T_mem_group)
      X.zClosed_group X.definedOver_group)
end Top
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- Groups.RSys.Sandwich
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
variable {K : IntermediateField ℚ ℂ} {I : Type*}
public abbrev Op (K : IntermediateField ℚ ℂ) (I : Type*) :=
  ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ
public structure Op.Natural (A : Op K I) : Prop where
  comm {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ} :
    X.IsHom Y f → f * A X = A Y * f
variable {A B : Op K I}
namespace Op.Natural
theorem T (i : I) : Natural (K := K) (fun X => (X.T i).val) where
  comm h := h.comm i
theorem zero : Natural (K := K) (I := I) (fun _ => 0) where
  comm _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
theorem one : Natural (K := K) (I := I) (fun _ => 1) where
  comm _ := by rw [Matrix.mul_one, Matrix.one_mul]
theorem add (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X + B X) where
  comm h := by rw [Matrix.mul_add, Matrix.add_mul, hA.comm h, hB.comm h]
theorem neg (hA : A.Natural) : Natural (fun X => -A X) where
  comm h := by rw [Matrix.mul_neg, Matrix.neg_mul, hA.comm h]
theorem sub (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X - B X) where
  comm h := by rw [Matrix.mul_sub, Matrix.sub_mul, hA.comm h, hB.comm h]
theorem mul (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X * B X) where
  comm h := by rw [← Matrix.mul_assoc, hA.comm h, Matrix.mul_assoc, hB.comm h, Matrix.mul_assoc]
theorem smul (hA : A.Natural) (c : ℂ) : Natural (fun X => c • A X) where
  comm h := by rw [Matrix.mul_smul, Matrix.smul_mul, hA.comm h]
theorem pow (hA : A.Natural) (k : ℕ) : Natural (fun X => A X ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => simp only [pow_succ]; exact ih.mul hA
theorem inv
    (F : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → GL n ℂ)
    (h : Natural (fun X => (F X).val)) :
    Natural (fun X => ((F X)⁻¹).val) where
  comm {n m _ _ _ _ X Y f} hf := by
    have aux := congrArg (fun a => ((F Y)⁻¹).val * (a * ((F X)⁻¹).val)) (h.comm hf)
    rw [Matrix.mul_assoc f, Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc (F Y).val,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at aux
    exact aux.symm
theorem T_inv (i : I) : Natural (K := K) (fun X => ((X.T i)⁻¹).val) :=
  inv (fun X => X.T i) (T i)
end Op.Natural
namespace Subquotient
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : RSys K I n} {Y : RSys K I m}
theorem exists_sandwich (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ),
    ∀ {A : Op K I}, A.Natural →
      A X = L.map (algebraMap ℚ ℂ) * A Y * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  obtain ⟨i', hi'rat, hi'inv⟩ := hi.rat.exists_leftInverse hi'
  obtain ⟨p', hp'rat, hp'inv⟩ := hp.rat.exists_rightInverse hp'
  have hL : IsRationalPoint ℚ (p * i') := fun σ hσ => by
    rw [twist_matrix_mul, hp.rat σ hσ, hi'rat σ hσ]
  have hR : IsRationalPoint ℚ (i * p') := fun σ hσ => by
    rw [twist_matrix_mul, hi.rat σ hσ, hp'rat σ hσ]
  obtain ⟨L, hL⟩ := isRationalPoint_matrix_iff_range.mp hL
  obtain ⟨R, hR⟩ := isRationalPoint_matrix_iff_range.mp hR
  refine ⟨L, R, fun {A} hA => ?_⟩
  rw [hL, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (A Y), ← hA.comm hi,
    Matrix.mul_assoc i, Matrix.mul_assoc, ← Matrix.mul_assoc i', hi'inv, Matrix.one_mul,
    ← Matrix.mul_assoc, hA.comm hp, Matrix.mul_assoc, hp'inv, Matrix.mul_one]
theorem exists_sandwich_T (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ), ∀ i,
      (X.T i).val = L.map (algebraMap ℚ ℂ) * (Y.T i).val * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  exact ⟨L, R, fun i => hLR (.T i)⟩
theorem op_eq (h : X.Subquotient Y) (hA : A.Natural) (hB : B.Natural) (hY : A Y = B Y) :
    A X = B X := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  rw [hLR hA, hLR hB, hY]
theorem T_eq (h : X.Subquotient Y) {i j} (hY : Y.T i = Y.T j) :
    X.T i = X.T j :=
  Units.ext (h.op_eq (.T i) (.T j) (congrArg Units.val hY))
theorem T_one (h : X.Subquotient Y) {i} (hY : Y.T i = 1) : X.T i = 1 :=
  Units.ext (h.op_eq (.T i) .one (congrArg Units.val hY))
theorem T_mul (h : X.Subquotient Y) {i j k} (hY : Y.T k = Y.T i * Y.T j) :
    X.T k = X.T i * X.T j :=
  Units.ext (h.op_eq (.T k) (.mul (.T i) (.T j)) (congrArg Units.val hY))
theorem T_commute (h : X.Subquotient Y) {i j} (hY : Commute (Y.T i) (Y.T j)) :
    Commute (X.T i) (X.T j) :=
  Units.ext (h.op_eq (.mul (.T i) (.T j)) (.mul (.T j) (.T i)) (congrArg Units.val hY.eq))
theorem T_scalar (h : X.Subquotient Y) {i} {c : ℂˣ} (hY : Y.T i = c • 1) :
    X.T i = c • 1 :=
  Units.ext (h.op_eq (.T i) (.smul .one c.val) (congrArg Units.val hY))
end Subquotient
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end
end

-- Groups.RSys.Stable
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
variable {n m R : Type*} [CommRing R] [Fintype n]
variable {A B : Matrix n n R} {S T : Submodule R (n → R)}
lemma matStable_iff_le_comap :
    MatStable A S ↔ S ≤ S.comap A.mulVecLin := .rfl
lemma matStable_iff_map_le :
    MatStable A S ↔ S.map A.mulVecLin ≤ S :=
  matStable_iff_le_comap.trans Submodule.map_le_iff_le_comap.symm
lemma MatStable.map_le (h : MatStable A S) : S.map A.mulVecLin ≤ S :=
  matStable_iff_map_le.mp h
lemma MatStable.le_comap (h : MatStable A S) : S ≤ S.comap A.mulVecLin := h
lemma MatStable.mem (h : MatStable A S) {v : n → R} (hv : v ∈ S) : A *ᵥ v ∈ S := h hv
lemma MatStable.mul (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A * B) S :=
  fun v hv => (mulVec_mulVec v A B) ▸ h (h' hv)
lemma MatStable.add (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A + B) S := by
  intro v hv
  rw [add_mulVec]
  exact S.add_mem (h hv) (h' hv)
lemma MatStable.smul (h : MatStable A S) (r : R) :
    MatStable (r • A) S := by
  intro v hv
  rw [smul_mulVec]
  exact S.smul_mem r (h hv)
lemma matStable_one [DecidableEq n] : MatStable 1 S := by
  intro v hv
  rwa [one_mulVec]
lemma matStable_zero : MatStable 0 S := by
  intro v _
  rw [zero_mulVec]
  exact S.zero_mem
public def matStabilizer [DecidableEq n] (S : Submodule R (n → R)) :
    Subalgebra R (Matrix n n R) where
  carrier := {A | MatStable A S}
  add_mem' := MatStable.add
  mul_mem' := MatStable.mul
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact matStable_one.smul r
lemma mem_matStabilizer [DecidableEq n] : A ∈ matStabilizer S ↔ MatStable A S := .rfl
lemma matStable_top : MatStable A ⊤ := fun _ _ => trivial
lemma matStable_bot : MatStable A ⊥ :=
  Module.End.invtSubmodule.bot_mem A.mulVecLin
lemma MatStable.inf (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊓ T) :=
  Module.End.invtSubmodule.inf_mem (f := A.mulVecLin) h h'
lemma MatStable.sup (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊔ T) :=
  Module.End.invtSubmodule.sup_mem (f := A.mulVecLin) h h'
lemma MatStable.iInf {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨅ i, U i) := by
  rw [matStable_iff_map_le]
  exact le_iInf fun i => (Submodule.map_mono (iInf_le U i)).trans (h i).map_le
lemma MatStable.iSup {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨆ i, U i) := by
  rw [matStable_iff_le_comap]
  exact iSup_le fun i => (h i).le_comap.trans (Submodule.comap_mono (le_iSup U i))
lemma matStable_span_iff {s : Set (n → R)} :
    MatStable A (Submodule.span R s) ↔ ∀ v ∈ s, A *ᵥ v ∈ Submodule.span R s := by
  rw [matStable_iff_le_comap, Submodule.span_le]
  exact ⟨fun h _ hv => h hv, fun h _ hv => h _ hv⟩
lemma matStable_span_singleton_iff {v : n → R} :
    MatStable A (R ∙ v) ↔ A *ᵥ v ∈ R ∙ v := by
  simp only [matStable_span_iff, Set.mem_singleton_iff, forall_eq]
section
variable [Fintype m] {C : Matrix m m R} {f : Matrix m n R}
variable {U : Submodule R (m → R)}
lemma MatStable.map (h : MatStable A S) (hf : f * A = C * f) :
    MatStable C (S.map f.mulVecLin) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, h hv, msq_mulVec hf v⟩
lemma MatStable.comap (h : MatStable C U) (hf : f * A = C * f) :
    MatStable A (U.comap f.mulVecLin) := by
  intro v hv
  change f *ᵥ A *ᵥ v ∈ U
  rw [msq_mulVec hf]
  exact h hv
lemma matStable_range_iff :
    MatStable C f.mulVecLin.range ↔
      (C * f).mulVecLin.range ≤ f.mulVecLin.range := by
  rw [matStable_iff_map_le, mat_range_mul]
omit [Fintype m] in
lemma matStable_ker_iff :
    MatStable A f.mulVecLin.ker ↔
      f.mulVecLin.ker ≤ (f * A).mulVecLin.ker := by
  rw [matStable_iff_le_comap, mat_ker_mul]
lemma matStable_range (h : f * A = C * f) :
    MatStable C f.mulVecLin.range := by
  rw [matStable_range_iff, ← h]
  exact mat_range_mul_le ..
lemma matStable_ker (h : f * A = C * f) :
    MatStable A f.mulVecLin.ker := by
  rw [matStable_ker_iff, h]
  exact mat_le_ker_mul ..
lemma matStable_range_iff_exists :
    MatStable C f.mulVecLin.range ↔ ∃ A : Matrix n n R, f * A = C * f :=
  ⟨fun h => mat_range_lift (matStable_range_iff.mp h),
    fun ⟨_, h⟩ => matStable_range h⟩
lemma matStable_ker_iff_exists (hf : Surjective f.mulVec) :
    MatStable A f.mulVecLin.ker ↔ ∃ C : Matrix m m R, f * A = C * f := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := mat_ker_desc hf (matStable_ker_iff.mp h)
    exact ⟨C, hC.symm⟩
  · rintro ⟨_, h⟩
    exact matStable_ker h
end
section
variable [DecidableEq n] {g : GL n R}
lemma MatStable.inv (h : MatStable g.val S) : MatStable (g⁻¹).val S := by
  let f := S.mapQ S g.val.mulVecLin h.le_comap
  have hf (v) : f (S.mkQ ((g⁻¹).val *ᵥ v)) = S.mkQ v :=
    congrArg (⇑S.mkQ) (gl_mulVec_inv_cancel g v)
  have hi : Injective f := by
    apply OrzechProperty.injective_of_surjective_endomorphism
    intro w
    obtain ⟨v, rfl⟩ := S.mkQ_surjective w
    exact ⟨_, hf v⟩
  intro v hv
  rw [← S.ker_mkQ, LinearMap.mem_ker] at hv ⊢
  exact hi (by rw [hf, hv, map_zero])
lemma MatStable.mem_iff (h : MatStable g.val S) {v : n → R} :
    g.val *ᵥ v ∈ S ↔ v ∈ S :=
  ⟨fun hv => gl_inv_mulVec_cancel g v ▸ h.inv hv, fun hv => h hv⟩
lemma MatStable.comap_eq (h : MatStable g.val S) :
    S.comap g.val.mulVecLin = S :=
  Submodule.ext fun _ => h.mem_iff
lemma MatStable.glSub_eq (h : MatStable g.val S) :
    glSub g S = S :=
  (glSub_eq_comap g S).trans h.inv.comap_eq
lemma MatStable.map_eq (h : MatStable g.val S) :
    S.map g.val.mulVecLin = S := h.glSub_eq
lemma matStable_iff_glSub :
    MatStable g.val S ↔ glSub g S = S :=
  ⟨fun h => h.glSub_eq, fun h => matStable_iff_map_le.mpr h.le⟩
open scoped Pointwise
lemma glSub_eq_smul (g : GL n R) (S : Submodule R (n → R)) :
    glSub g S = g • S := rfl
public def glSubStabilizer (S : Submodule R (n → R)) : Subgroup (GL n R) :=
  MulAction.stabilizer _ S
lemma mem_glSubStabilizer :
    g ∈ glSubStabilizer S ↔ MatStable g.val S :=
  matStable_iff_glSub.symm
end
lemma exists_gl_of_range_eq [DecidableEq n]
    {i j : Matrix m n R} (hi : Injective i.mulVec) (hj : Injective j.mulVec)
    (h : i.mulVecLin.range = j.mulVecLin.range) :
    ∃ a : GL n R, i * a.val = j := by
  obtain ⟨A, hA⟩ := mat_range_lift h.ge
  obtain ⟨B, hB⟩ := mat_range_lift h.le
  refine ⟨⟨A, B, mat_cancel_left hi ?_, mat_cancel_left hj ?_⟩, hA⟩
  · rw [← Matrix.mul_assoc, hA, hB, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, hB, hA, Matrix.mul_one]
variable [Fintype m] [DecidableEq m]
lemma exists_gl_of_ker_eq {p q : Matrix m n R}
    (hp : Surjective p.mulVec) (hq : Surjective q.mulVec)
    (h : p.mulVecLin.ker = q.mulVecLin.ker) :
    ∃ b : GL m R, b.val * p = q := by
  obtain ⟨A, hA⟩ := mat_ker_desc hp h.le
  obtain ⟨B, hB⟩ := mat_ker_desc hq h.ge
  refine ⟨⟨A, B, mat_cancel_right hq ?_, mat_cancel_right hp ?_⟩, hA⟩
  · rw [Matrix.mul_assoc, hB, hA, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hA, hB, Matrix.one_mul]
variable [DecidableEq n] {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma exists_msq_of_glSub_range (hi : Injective f.mulVec) (hi' : Injective f'.mulVec)
    (h : glSub b f.mulVecLin.range = f'.mulVecLin.range) :
    ∃ a : GL n R, f' * a.val = b.val * f :=
  exists_gl_of_range_eq hi' (minj_mul (minj_gl b) hi) (by rw [mat_range_mul]; exact h.symm)
lemma exists_msq_of_glSub_ker (hs : Surjective f.mulVec) (hs' : Surjective f'.mulVec)
    (h : glSub a f.mulVecLin.ker = f'.mulVecLin.ker) :
    ∃ b : GL m R, f' * a.val = b.val * f := by
  have he : f.mulVecLin.ker = (f' * a.val).mulVecLin.ker := by
    rw [mat_ker_mul, ← h]
    exact ((glSub a).symm_apply_apply _).symm
  obtain ⟨b, hb⟩ := exists_gl_of_ker_eq hs (msurj_mul hs' (msurj_gl a)) he
  exact ⟨b, hb.symm⟩
lemma MatStable.lift_gl (h : MatStable b.val f.mulVecLin.range)
    (hi : Injective f.mulVec) :
    ∃ a : GL n R, f * a.val = b.val * f :=
  exists_msq_of_glSub_range hi hi h.glSub_eq
lemma MatStable.desc_gl (h : MatStable a.val f.mulVecLin.ker)
    (hs : Surjective f.mulVec) :
    ∃ b : GL m R, f * a.val = b.val * f :=
  exists_msq_of_glSub_ker hs hs h.glSub_eq
variable {G : Type*} [Monoid G]
lemma exists_lift_gl (ρ : G →* GL m R)
    (hi : Injective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.range) :
    ∃ σ : G →* GL n R, ∀ g, f * (σ g).val = (ρ g).val * f := by
  choose σ hσ using fun g => (h g).lift_gl hi
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_mul, Units.val_mul, Units.val_mul]
    exact (msq_mul (hσ _) (hσ _)).symm
lemma exists_desc_gl (ρ : G →* GL n R)
    (hs : Surjective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.ker) :
    ∃ σ : G →* GL m R, ∀ g, f * (ρ g).val = (σ g).val * f := by
  choose σ hσ using fun g => (h g).desc_gl hs
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_mul, Units.val_mul, Units.val_mul]
    exact msq_mul (hσ _) (hσ _)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.TateDefs
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section matrix
variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
public def gl1 : GL Unit R ≃* Rˣ :=
  Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv
lemma gl1_val (g : GL Unit R) : (gl1 g).val = g.val () () := rfl
lemma gl1_symm_val (a : Rˣ) : (gl1.symm a).val () () = a.val := rfl
lemma gl1_eq_det (g : GL Unit R) : gl1 g = g.det :=
  Units.ext (Matrix.det_unique g.val).symm
@[simp] lemma gl1_smul (a : Rˣ) (g : GL Unit R) :
    gl1 (a • g) = a * gl1 g := Units.ext rfl
@[simp] lemma gl1_scalar (a : Rˣ) : gl1 (GeneralLinearGroup.scalar Unit a) = a :=
  Units.ext (Matrix.diagonal_apply_eq (fun _ => a.val) ())
lemma gl1_symm_eq_scalar (a : Rˣ) : gl1.symm a = GeneralLinearGroup.scalar Unit a :=
  gl1.injective (by simp)
lemma gl1_smul_eq (g h : GL Unit R) : gl1 g • h = g * h :=
  gl1.injective (by simp)
lemma gl_unit_comm (g h : GL Unit R) : g * h = h * g :=
  gl1.injective (by simp [mul_comm])
lemma gl_smul_val (a : Rˣ) (g : GL n R) : (a • g).val = a.val • g.val := rfl
lemma gl_smul_inv_val (a : Rˣ) (g : GL n R) :
    ((a • g)⁻¹).val = (a⁻¹).val • (g⁻¹).val := rfl
lemma gl_smul_inv (a : Rˣ) (g : GL n R) : (a • g)⁻¹ = a⁻¹ • g⁻¹ := Units.ext rfl
lemma gl_smul_mul (a : Rˣ) (g h : GL n R) : a • g * h = a • (g * h) :=
  Units.ext (smul_mul_assoc a g.val h.val)
lemma gl_mul_smul (a : Rˣ) (g h : GL n R) : g * a • h = a • (g * h) :=
  Units.ext (_root_.mul_smul_comm a g.val h.val)
lemma gl_smul_mul_smul (a : Rˣ) (g : GL n R) (b : Rˣ) (h : GL n R) :
    a • g * b • h = (a * b) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, mul_smul]
lemma gl_smul_eq_scalar (a : Rˣ) (g : GL n R) :
    a • g = GeneralLinearGroup.scalar n a * g :=
  Units.ext (Algebra.smul_def a.val g.val)
lemma gl_smul_zpow (a : Rˣ) (g : GL n R) (z : ℤ) :
    (a • g) ^ z = (a ^ z) • (g ^ z) := by
  rw [gl_smul_eq_scalar, gl_smul_eq_scalar, map_zpow,
    Commute.mul_zpow (GeneralLinearGroup.scalar_commute ..)]
lemma gl1_smul_eq_reindex (t : GL Unit R) (g : GL n R) :
    gl1 t • g = glReindex (Equiv.prodPUnit n) (glTens (g, t)) := by
  ext i j
  exact _root_.mul_comm (t.val () ()) (g.val i j)
lemma glDual_unit (g : GL Unit R) : glDual g = g⁻¹ := Units.ext rfl
lemma glDual_smul (a : Rˣ) (g : GL n R) : glDual (a • g) = a⁻¹ • glDual g := Units.ext rfl
variable {m : Type*} [DecidableEq m] [Fintype m]
lemma glSum_smul (a : Rˣ) (g : GL n R) (h : GL m R) :
    glSum (a • g, a • h) = a • glSum (g, h) := by
  rw [Units.ext_iff, glSum_val, gl_smul_val _ (glSum _), glSum_val, fromBlocks_smul,
    smul_zero, smul_zero]
  rfl
lemma glTens_smul_left (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (a • g, h) = a • glTens (g, h) :=
  Units.ext (smul_kronecker a g.val h.val)
lemma glTens_smul_right (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (g, a • h) = a • glTens (g, h) :=
  Units.ext (kronecker_smul a g.val h.val)
lemma glReindex_smul (e : n ≃ m) (a : Rˣ) (g : GL n R) :
    glReindex e (a • g) = a • glReindex e g := rfl
variable {S : Type*} [CommRing S]
lemma gl1_map (σ : R →+* S) (t : GL Unit R) :
    gl1 (GeneralLinearGroup.map σ t) = Units.map σ.toMonoidHom (gl1 t) := rfl
lemma gl_map_smul (σ : R →+* S) (a : Rˣ) (g : GL n R) :
    GeneralLinearGroup.map σ (a • g) = Units.map σ.toMonoidHom a • GeneralLinearGroup.map σ g := by
  rw [gl_smul_eq_scalar, map_mul, GeneralLinearGroup.map_scalar, ← gl_smul_eq_scalar]
  rfl
end matrix
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m) (t t' : RSys K I Unit)
public def lineTwist : RSys K I n where
  P := gl1 t.P • X.P
  T i := gl1 (t.T i) • X.T i
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_su0} X t)) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} t)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_su0} X t) i) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} t i)) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
public def linePow (a : ℤ) : RSys K I Unit where
  P := t.P ^ a
  T i := t.T i ^ a
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (a : ℤ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_su0} t a)) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} t) a) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (a : ℤ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_su0} t a) i) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} t i) a) := by intros; rfl
public def tateTwist (a : ℤ) : RSys K I n := X.lineTwist (t.linePow a)
@[simp] lemma tateTwist_P (a : ℤ) : (X.tateTwist t a).P = (gl1 t.P ^ a) • X.P := by
  rw [tateTwist, lineTwist_P, linePow_P, map_zpow]
@[simp] lemma tateTwist_T (a : ℤ) (i : I) :
    (X.tateTwist t a).T i = (gl1 (t.T i) ^ a) • X.T i := by
  rw [tateTwist, lineTwist_T, linePow_T, map_zpow]
lemma lineTwist_eq_tens :
    X.lineTwist t = (X.tens t).reindex (Equiv.prodPUnit n) :=
  RSys.ext (gl1_smul_eq_reindex ..) (funext fun _ => gl1_smul_eq_reindex ..)
lemma lineTwist_comm : t.lineTwist t' = t'.lineTwist t := by
  simp only [RSys.ext_iff, funext_iff, lineTwist_P, lineTwist_T, gl1_smul_eq, gl_unit_comm,
    implies_true, and_self]
@[simp] lemma lineTwist_unit : X.lineTwist (unit K I) = X := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma unit_lineTwist : (unit K I).lineTwist t = t := by
  rw [lineTwist_comm, lineTwist_unit]
lemma lineTwist_assoc :
    (X.lineTwist t).lineTwist t' = X.lineTwist (t.lineTwist t') := by
  simp [RSys.ext_iff, funext_iff, mul_smul]
@[simp] lemma lineTwist_dual_self : t.lineTwist t.dual = unit K I := by
  simp [RSys.ext_iff, funext_iff, gl1_smul_eq, glDual_unit, -map_inv]
@[simp] lemma lineTwist_lineTwist_dual : (X.lineTwist t).lineTwist t.dual = X := by
  rw [lineTwist_assoc, lineTwist_dual_self, lineTwist_unit]
@[simp] lemma linePow_zero : t.linePow 0 = unit K I := by simp [RSys.ext_iff, funext_iff]
@[simp] lemma linePow_one : t.linePow 1 = t := by simp [RSys.ext_iff, funext_iff]
lemma linePow_neg (a : ℤ) : t.linePow (-a) = (t.linePow a).dual := by
  simp [RSys.ext_iff, funext_iff, glDual_unit]
@[simp] lemma linePow_neg_one : t.linePow (-1) = t.dual := by rw [linePow_neg, linePow_one]
lemma linePow_add (a b : ℤ) : t.linePow (a + b) = (t.linePow a).lineTwist (t.linePow b) := by
  rw [lineTwist_comm]
  simp [RSys.ext_iff, funext_iff, _root_.zpow_add, gl1_smul_eq, -map_zpow]
lemma linePow_mul (a b : ℤ) : t.linePow (a * b) = (t.linePow a).linePow b := by
  simp [RSys.ext_iff, funext_iff, _root_.zpow_mul]
lemma tateTwist_add (a b : ℤ) :
    X.tateTwist t (a + b) = (X.tateTwist t a).tateTwist t b := by
  rw [tateTwist, linePow_add, ← lineTwist_assoc, tateTwist, tateTwist]
@[simp] lemma tateTwist_zero : X.tateTwist t 0 = X := by
  rw [tateTwist, linePow_zero, lineTwist_unit]
lemma tateTwist_one : X.tateTwist t 1 = X.lineTwist t := by rw [tateTwist, linePow_one]
@[simp] lemma unit_tateTwist (a : ℤ) : (unit K I).tateTwist t a = t.linePow a :=
  unit_lineTwist ..
lemma tateTwist_dual (a : ℤ) : X.tateTwist t.dual a = X.tateTwist t (-a) := by
  rw [tateTwist, tateTwist, ← linePow_neg_one, ← linePow_mul, neg_one_mul]
@[simp] lemma tateTwist_tateTwist_neg (a : ℤ) :
    (X.tateTwist t a).tateTwist t (-a) = X := by
  rw [← tateTwist_add, add_neg_cancel, tateTwist_zero]
@[simp] lemma tateTwist_neg_tateTwist (a : ℤ) :
    (X.tateTwist t (-a)).tateTwist t a = X := by
  rw [← tateTwist_add, neg_add_cancel, tateTwist_zero]
lemma dual_lineTwist : (X.lineTwist t).dual = X.dual.lineTwist t.dual := by
  simp [RSys.ext_iff, funext_iff, glDual_smul, glDual_unit]
lemma dual_tateTwist (a : ℤ) :
    (X.tateTwist t a).dual = X.dual.tateTwist t (-a) := by
  rw [tateTwist, dual_lineTwist, tateTwist, linePow_neg]
lemma sum_lineTwist : (X.lineTwist t).sum (Y.lineTwist t) = (X.sum Y).lineTwist t :=
  RSys.ext (glSum_smul ..) (funext fun _ => glSum_smul ..)
lemma tens_lineTwist_left : (X.lineTwist t).tens Y = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_left ..) (funext fun _ => glTens_smul_left ..)
lemma tens_lineTwist_right : X.tens (Y.lineTwist t) = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_right ..) (funext fun _ => glTens_smul_right ..)
lemma tens_lineTwist :
    (X.lineTwist t).tens (Y.lineTwist t') = (X.tens Y).lineTwist (t.lineTwist t') := by
  rw [tens_lineTwist_right, tens_lineTwist_left, lineTwist_assoc]
lemma sum_tateTwist (a : ℤ) :
    (X.tateTwist t a).sum (Y.tateTwist t a) = (X.sum Y).tateTwist t a :=
  sum_lineTwist ..
lemma tens_tateTwist_left (a : ℤ) :
    (X.tateTwist t a).tens Y = (X.tens Y).tateTwist t a :=
  tens_lineTwist_left ..
lemma tens_tateTwist_right (a : ℤ) :
    X.tens (Y.tateTwist t a) = (X.tens Y).tateTwist t a :=
  tens_lineTwist_right ..
lemma tens_tateTwist (a b : ℤ) :
    (X.tateTwist t a).tens (Y.tateTwist t b) = (X.tens Y).tateTwist t (a + b) := by
  rw [tens_tateTwist_right, tens_tateTwist_left, tateTwist_add]
@[simp] lemma lineTwist_dR (f : Matrix m n ℂ) :
    (X.lineTwist t).dR (Y.lineTwist t) f = X.dR Y f := by
  rw [dR, dR, lineTwist_P, lineTwist_P, Units.val_smul, gl_smul_inv, Units.val_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul]
@[simp] lemma tateTwist_dR (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).dR (Y.tateTwist t a) f = X.dR Y f :=
  lineTwist_dR ..
section
variable {X Y}
lemma IsHom.lineTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f where
  rat := h.rat
  rat_dR := by rw [lineTwist_dR]; exact h.rat_dR
  comm i := by
    rw [lineTwist_T, lineTwist_T, gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul,
      h.comm]
lemma IsHom.tateTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) (a : ℤ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f :=
  h.lineTwist _
lemma Subquotient.lineTwist (h : X.Subquotient Y) :
    (X.lineTwist t).Subquotient (Y.lineTwist t) := by
  obtain ⟨u, Z, i, p, him, hii, hpm, hps⟩ := h
  exact ⟨u, Z.lineTwist t, i, p, him.lineTwist t, hii, hpm.lineTwist t, hps⟩
lemma Subquotient.tateTwist (h : X.Subquotient Y) (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) :=
  h.lineTwist _
end
lemma lineTwist_isHom (f : Matrix m n ℂ) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f ↔ X.IsHom Y f :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isHom (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f ↔ X.IsHom Y f :=
  lineTwist_isHom ..
lemma lineTwist_subquotient :
    (X.lineTwist t).Subquotient (Y.lineTwist t) ↔ X.Subquotient Y :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_subquotient (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) ↔ X.Subquotient Y :=
  lineTwist_subquotient ..
@[simp] lemma lineTwist_dRSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).dRSub U = X.dRSub U := by
  rw [dRSub, dRSub, lineTwist_P, gl_smul_val]
  change Submodule.map (Matrix.toLin' _) U = _
  rw [map_smul]
  exact Submodule.map_smul _ _ _ (Units.ne_zero _)
@[simp] lemma tateTwist_dRSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).dRSub U = X.dRSub U :=
  lineTwist_dRSub ..
variable {X} in
lemma IsSub.lineTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) :
    (X.lineTwist t).IsSub U where
  defined := h.defined
  defined_dR := by rw [lineTwist_dRSub]; exact h.defined_dR
  stable i _ hv := by
    rw [lineTwist_T, gl_smul_val, smul_mulVec]
    exact U.smul_mem _ (h.stable i hv)
variable {X} in
lemma IsSub.tateTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) (a : ℤ) :
    (X.tateTwist t a).IsSub U :=
  h.lineTwist _
lemma lineTwist_isSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).IsSub U ↔ X.IsSub U :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).IsSub U ↔ X.IsSub U :=
  lineTwist_isSub ..
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- Exponential.Displacement.Code
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
public def seed (i : Fin (H.e + 1)) : Fin H.e → MvPolynomial (Coord ι ν) ℤ :=
  Fin.lastCases H.u (fun t => Pi.single t H.d) i
@[simp] lemma seed_top : H.seed (Fin.last _) = H.u := by simp [seed]
@[simp] lemma seed_low (t : Fin H.e) : H.seed t.castSucc = Pi.single t H.d := by simp [seed]
public def dBase : ℕ :=
  max H.d.totalDegree (max
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.seed i j).totalDegree)
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.c i j).totalDegree))
public def deg (J N : ℕ) : ℕ :=
  J + (N + 1) * H.dBase
public abbrev Track (J N : ℕ) :=
  Fin H.e × Mon (Coord ι ν) (H.deg J N)
public abbrev Space (J N : ℕ) :=
  Option (Fin H.e ⊕ Fin H.e) × H.Track J N
public abbrev ArgA (J : ℕ) := Fin (H.e + 1) × Mon (Coord ι ν) J
public abbrev ArgB (J : ℕ) := Fin H.e × Mon (Coord ι ν) J
public def runP (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) (r : Fin H.e) :
    MvPolynomial (Coord ι ν) ℤ :=
  monomial m.val 1 * (H.d ^ (N-l) * ((H.c ^ l) *ᵥ H.seed i) r)
private lemma totalDegree_running (l : ℕ) (i : Fin (H.e+1)) (r : Fin H.e) :
    (((H.c ^ l) *ᵥ H.seed i) r).totalDegree ≤ (l+1) * H.dBase := by
  induction l generalizing r with
  | zero =>
    rw [pow_zero, one_mulVec, zero_add, one_mul, dBase]
    refine le_max_of_le_right (le_max_of_le_left ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ r) le_rfl)
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec, Nat.add_comm (l+1) 1, add_mul, one_mul]
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (ih j))
    unfold dBase
    refine le_max_of_le_right (le_max_of_le_right ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ r) (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
lemma totalDegree_runP {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (r : Fin H.e) :
    (H.runP N l i m r).totalDegree ≤ H.deg J N := by
  unfold runP deg
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans m.le) ?_)
  rw [show N+1 = (N-l) + (l+1) by omega, add_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (le_max_left ..)))
    (H.totalDegree_running ..))
public def column (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.Track J N → ℤ :=
  fun p => coeffVec _ (H.runP N l i m p.1) p.2
variable {R : Type*} [CommRing R]
public def probe (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.Track J N → R :=
  fun p => b p.1 * evalVec _ z p.2
lemma probe_dot_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l i m p : R)) =
      (aeval z H.d ^ (N-l) *
        ((b ᵥ* (H.c.map (aeval z) ^ l)) ⬝ᵥ (aeval z ∘ H.seed i))) *
      evalVec J z m := by
  rw [dotProduct, Fintype.sum_prod_type, ← dotProduct_mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [probe, column, mul_assoc, ← Finset.mul_sum]
  have hs : (∑ i', evalVec (H.deg J N) z i' * ↑(coeffVec _ (H.runP N l i m r) i')) =
      aeval z (H.runP N l i m r) := by
    change (evalVec (H.deg J N) z ⬝ᵥ _) = _
    rw [dotProduct_comm]
    exact map_coeffVec_dotProduct (Int.castRingHom R) z (H.totalDegree_runP hl i m r)
  rw [hs, runP, map_mul, aeval_monomial, map_one, one_mul, map_mul, _root_.map_pow]
  let f := (aeval z (R := ℤ)).toRingHom
  rw [show aeval z (((H.c ^ l) *ᵥ H.seed i) r) = _ from f.map_mulVec _ _ _, Matrix.map_pow]
  unfold f evalVec
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  ring
lemma aeval_seed_low (z : Coord ι ν → R) (t : Fin H.e) :
    aeval z ∘ H.seed t.castSucc = Pi.single t (aeval z H.d) := by
  rw [seed_low]
  funext j
  simp [Pi.single_apply, apply_ite (aeval z)]
public def fstLane : Fin H.e := ⟨0, H.e_pos⟩
lemma probe_dot_zero {l : ℕ} (hl : l ≤ N) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R)
    (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l 0 m p : R)) =
      (aeval z H.d ^ (N-l+1) * ((b ᵥ* (H.c.map (aeval z) ^ l)) H.fstLane)) *
      evalVec J z m := by
  rw [probe_dot_column _ hl, show (0 : Fin (H.e+1)) = H.fstLane.castSucc from rfl,
    aeval_seed_low, dotProduct_single, pow_succ]
  ring
public def tagRow {R' : Type*} (χ : H.Track J N → R')
    (η ψ : Fin H.e → H.Track J N → R') :
    H.Space J N → R' :=
  fun p => p.1.elim χ (Sum.elim η ψ) p.2
public def diff (i : Fin (H.e+1)) (j : Fin H.e) : Fin (H.e+1) :=
  ⟨i.val - 1 - j.val, by omega⟩
public def matA (J N l : ℕ) : Matrix (H.Space J N) (H.ArgA J) ℤ :=
  .of fun p im =>
    H.tagRow
      (H.column N l im.1 im.2)
      (fun j => if j.val < im.1.val then H.column N l (H.diff im.1 j) im.2 else 0)
      0
      p
public def matB (J N l : ℕ) : Matrix (H.Space J N) (H.ArgB J) ℤ :=
  .of fun p im =>
    H.tagRow
      0
      (Pi.single im.1 ((-(l:ℤ)) • H.column N l 0 im.2))
      (Pi.single im.1 (H.column N l 0 im.2))
      p
variable (χ : H.Track J N → R) (η ψ : Fin H.e → H.Track J N → R)
lemma row_matA (l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matA J N l).map (Int.castRingHom R))) (i,m) =
      χ ⬝ᵥ (fun p => (H.column N l i m p : R)) +
      ∑ j, if j.val < i.val then
        η j ⬝ᵥ (fun p => (H.column N l (H.diff i j) m p : R)) else 0 := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matA, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp
lemma row_matB (l : ℕ) (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matB J N l).map (Int.castRingHom R))) (i,m) =
      -(l:R) * (η i ⬝ᵥ (fun p => (H.column N l 0 m p : R))) +
      ψ i ⬝ᵥ (fun p => (H.column N l 0 m p : R)) := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matB, Pi.single_apply, ite_apply, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
public def wpowers : Fin H.e → ℂ := fun r => H.w ^ r.val
public def evalTrack : H.Track J N → ℂ :=
  ((aeval x H.d ^ (N+1))⁻¹) • H.probe x H.wpowers
public def ev (t : ℂ) : H.Space J N → ℂ :=
  H.tagRow H.evalTrack
    (fun j => ((t-H.w) * t ^ j.val) • H.evalTrack)
    (fun j => t ^ (H.e+1+j.val) • H.evalTrack - t ^ j.val • (H.D ∘ H.evalTrack))
lemma wpowers_mul (l : ℕ) :
    H.wpowers ᵥ* (H.c.map (aeval x) ^ l) =
      (aeval x H.d * y) ^ l • H.wpowers := by
  have hone : H.wpowers ᵥ* (H.c.map (aeval x)) = (aeval x H.d * y) • H.wpowers := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, wpowers, H.y_mul]
    exact dotProduct_comm ..
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hone, smul_smul, ← pow_succ]
lemma wpowers_seed (i : Fin (H.e+1)) :
    H.wpowers ⬝ᵥ (aeval x ∘ H.seed i) = aeval x H.d * H.w ^ i.val := by
  induction i using Fin.lastCases with
  | last =>
    rw [seed_top, Fin.val_last, H.w_pow, dotProduct_comm]
    rfl
  | cast j =>
    rw [aeval_seed_low, dotProduct_single]
    exact mul_comm ..
lemma evalTrack_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.evalTrack ⬝ᵥ (fun p => (H.column N l i m p : ℂ)) =
      y^l * evalVec J x m * H.w ^ i.val := by
  rw [evalTrack, smul_dotProduct, smul_eq_mul, probe_dot_column _ hl, wpowers_mul,
    smul_dotProduct, smul_eq_mul, wpowers_seed, mul_pow,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ H.d_ne)]
  rw [pow_succ _ N, show aeval x H.d ^ N = aeval x H.d ^ (N-l) * aeval x H.d ^ l by
    rw [← pow_add, Nat.sub_add_cancel hl]]
  ring
private lemma telescope {n m : ℕ} (h : n ≤ m) (a w t : ℂ) :
    a * w^n +
      (∑ j : Fin m, if j.val < n then
        ((t-w) * t^j.val) * (a * w^(n-1-j.val)) else 0) =
    a * t^n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j < n then ((t-w) * t^j) * (a * w^(n-1-j)) else 0),
    ← Finset.sum_filter, show {j ∈ Finset.range m | j < n} = Finset.range n by
      ext; simp; omega, ← eq_sub_iff_add_eq',
    ← mul_sub, ← geom_sum₂_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)
lemma ev_matA {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matA J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val * evalVec J x m) := by
  rw [ev, row_matA]
  simp only [smul_dotProduct, smul_eq_mul, evalTrack_column _ hl, diff]
  rw [telescope (Nat.le_of_lt_succ i.isLt)]
  ring
private lemma dyPow (l : ℕ) : H.D (y^l) = (l:ℂ) * H.w * y^l := by
  have : H.D y = H.w * y := (eq_div_iff H.y_ne).mp H.w_eq |>.symm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, H.D.leibniz, ih, this, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring
private lemma dDot {ι' : Type*} [Fintype ι'] (u : ι' → ℂ) (v : ι' → ℤ) :
    (H.D ∘ u) ⬝ᵥ (fun p => (v p : ℂ)) = H.D (u ⬝ᵥ (fun p => (v p : ℂ))) := by
  simp [dotProduct, H.D.leibniz, mul_comm]
lemma ev_matB {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matB J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val *
        ((t^(H.e+1) - (l:ℂ) * t) * evalVec J x m - H.D (evalVec J x m))) := by
  rw [ev, row_matB, sub_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, dDot, evalTrack_column _ hl, Fin.val_zero,
    pow_zero, mul_one]
  rw [H.D.leibniz, dyPow, smul_eq_mul, smul_eq_mul]
  ring
lemma linearIndependent_scale {ι' : Type*} {v : ι' → ℂ}
    (h : LinearIndependent ℚ v) {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent ℚ (c • v) :=
  h.map' (LinearMap.mulLeft ℚ c) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))
lemma linearIndependent_evalTrack :
    LinearIndependent ℚ (H.evalTrack (J := J) (N := N)) := by
  unfold evalTrack
  refine linearIndependent_scale ?_ (inv_ne_zero (pow_ne_zero _ H.d_ne))
  have hmem : (aeval x (R:=ℚ)).range ≤ (argField x).toSubalgebra := by
    rw [aeval_range]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ..)
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨r,m⟩
  let p r := fromCoeffs (fun m => c (r,m))
  let b (r : Fin H.e) : argField x := ⟨aeval x (p r), hmem ⟨_, rfl⟩⟩
  have hb : b r = 0 := by
    apply Fintype.linearIndependent_iff.mp H.linearIndependent
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change aeval x (p i) * H.wpowers i = _
    rw [show p i = fromCoeffs _ from rfl, aeval_fromCoeffs, dotProduct, Finset.sum_mul]
    simp only [Algebra.smul_def, probe]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hz : p r = 0 := H.indep (by rw [map_zero]; exact congrArg Subtype.val hb)
  unfold p at hz
  simpa using congrArg (fun p => coeffVec _ p m) hz
private lemma triangular {α β : Type*} [Fintype α] [Fintype β]
    {v : β → ℂ} (hv : LinearIndependent ℚ v)
    (P : α × β → Polynomial ℂ) (n : α → ℕ) (inj : Function.Injective n)
    (hc : ∀ a b, (P (a,b)).coeff (n a) = v b)
    (hz : ∀ a b m, n a < m → (P (a,b)).coeff m = 0) :
    LinearIndependent ℚ P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h p
  by_contra hp
  let s := Finset.univ.filter fun q => c q ≠ 0
  obtain ⟨⟨a,b⟩, hmem, hmax⟩ :=
    s.exists_max_image (fun q => n q.1) ⟨p, by simpa [s]⟩
  apply (Finset.mem_filter.mp hmem).2
  refine Fintype.linearIndependent_iff.mp hv (fun b => c (a,b)) ?_ b
  have eqn := congrArg (fun f : Polynomial ℂ => f.coeff (n a)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero] at eqn
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at eqn
  · simpa only [hc] using eqn
  · intro a' _ hne
    apply Finset.sum_eq_zero
    intro b' _
    by_cases h' : c (a',b') = 0
    · rw [h', zero_smul]
    · rw [hz _ _ _ (lt_of_le_of_ne (hmax (a',b') (by simpa [s])) (inj.ne hne)), smul_zero]
private lemma specializeIndependent {α : Type*} [Fintype α]
    {P : α → Polynomial ℂ} (hp : LinearIndependent ℚ P)
    {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (fun i => (P i).eval t) := by
  classical
  let S := ⋃ c : {c : α → ℚ // c ≠ 0}, {t | (∑ i, c.val i • P i).IsRoot t}
  have hS : S.Countable := Set.countable_iUnion fun c =>
    (Polynomial.finite_setOfPred_isRoot (fun h => c.property
      (funext (Fintype.linearIndependent_iff.mp hp c.val h)))).countable
  obtain ⟨t,ht,h⟩ := Set.not_subset.mp (fun h => hs (hS.mono h))
  refine ⟨t, ht, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  by_contra hn
  apply h
  apply Set.mem_iUnion.mpr
  refine ⟨⟨c, fun hz => hn (congrFun hz i)⟩, ?_⟩
  change Polynomial.evalRingHom t (∑ i, c i • P i) = 0
  simp only [map_sum, map_rat_smul]
  exact hc
lemma exists_ev (J N : ℕ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (H.ev (J:=J) (N:=N) t) := by
  let n : Option (Fin H.e ⊕ Fin H.e) → ℕ :=
    fun o => o.elim 0 (Sum.elim (fun j => j.val+1) (fun j => H.e+1+j.val))
  let P : H.Space J N → Polynomial ℂ :=
    fun ap =>
      Polynomial.monomial (n ap.1) (H.evalTrack ap.2) -
      H.tagRow 0
        (fun j p => Polynomial.monomial j.val (H.w * H.evalTrack p))
        (fun j p => Polynomial.monomial j.val (H.D (H.evalTrack p))) ap
  have hp : LinearIndependent ℚ P := by
    apply triangular H.linearIndependent_evalTrack P n
    · rintro (_|j|j) (_|k|k) <;> simp [n] <;> omega
    · rintro (_|j|j) p <;> simp [P, n, tagRow, Polynomial.coeff_monomial]
    · rintro (_|j|j) p m h <;> simp [n] at h <;>
        simp [P, n, tagRow, Polynomial.coeff_monomial, Polynomial.coeff_C, h.ne] <;> omega
  obtain ⟨t,ht,h⟩ := specializeIndependent hp hs
  have he : H.ev t = fun i => (P i).eval t := by
    funext i
    rcases i with ⟨(_|j|j),p⟩ <;>
      simp [ev, P, n, tagRow, Polynomial.eval_monomial] <;> ring
  exact ⟨t,ht,he.symm ▸ h⟩
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- Shared.PolyAction.Span
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- Groups.RSys.Gen
section
section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
lemma twist_glSum (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glSum (x, y)) = glSum (twist σ x, twist σ y) :=
  map_glSum σ.toRingHom x y
lemma twist_glTens (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glTens (x, y)) = glTens (twist σ x, twist σ y) :=
  map_glTens σ.toRingHom x y
lemma twist_glDual (σ : GalC) (x : GL n ℂ) :
    twist σ (glDual x) = glDual (twist σ x) :=
  map_glDual σ.toRingHom x
lemma twist_glReindex (σ : GalC) (e : n ≃ m) (x : GL n ℂ) :
    twist σ (glReindex e x) = glReindex e (twist σ x) :=
  map_glReindex σ.toRingHom e x
lemma TensorExpr.twist_eval (σ : GalC) (e : TensorExpr) (x : GL n ℂ) :
    twist σ (e.eval x) = e.eval (twist σ x) :=
  e.map_eval σ.toRingHom x
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : RSys K I n) (Y : RSys K I m)
@[simp]
lemma trivialSys_jump (σ) :
    (trivialSys K I n).jump σ = 1 := by
  simp [jump]
@[simp]
lemma unit_jump (σ) :
    (unit K I).jump σ = 1 := by
  simp [jump]
@[simp]
lemma sum_jump (σ) :
    (X.sum Y).jump σ = glSum (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [sum_P, twist_glSum, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma tens_jump (σ) :
    (X.tens Y).jump σ = glTens (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [tens_P, twist_glTens, ← map_inv, ← map_mul]
  rfl
@[simp]
lemma dual_jump (σ) :
    X.dual.jump σ = glDual (X.jump σ) := by
  unfold jump
  rw [dual_P, twist_glDual, ← map_inv, ← map_mul]
@[simp]
lemma eval_jump (e : TensorExpr) (σ) :
    (X.eval e).jump σ = e.eval (X.jump σ) := by
  unfold jump
  rw [eval_P, TensorExpr.twist_eval, ← map_inv, ← map_mul]
@[simp]
lemma reindex_jump (e : n ≃ m) (σ) :
    (X.reindex e).jump σ = glReindex e (X.jump σ) := by
  unfold jump
  rw [reindex_P, twist_glReindex, ← map_inv, ← map_mul]
@[simp]
lemma trivialSys_gen (i) :
    (trivialSys K I n).gen i = 1 := by
  cases i
  · rfl
  · exact trivialSys_jump ..
@[simp]
lemma unit_gen (i) :
    (unit K I).gen i = 1 := by
  cases i
  · rfl
  · exact unit_jump ..
@[simp]
lemma sum_gen (i) :
    (X.sum Y).gen i = glSum (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact sum_jump ..
@[simp]
lemma tens_gen (i) :
    (X.tens Y).gen i = glTens (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact tens_jump ..
@[simp]
lemma dual_gen (i) :
    X.dual.gen i = glDual (X.gen i) := by
  cases i
  · rfl
  · exact dual_jump ..
@[simp]
lemma eval_gen (e : TensorExpr) (i) :
    (X.eval e).gen i = e.eval (X.gen i) := by
  cases i
  · rfl
  · exact eval_jump ..
@[simp]
lemma reindex_gen (e : n ≃ m) (i) :
    (X.reindex e).gen i = glReindex e (X.gen i) := by
  cases i
  · rfl
  · exact reindex_jump ..
@[simp]
lemma jump_refl : X.jump (.refl _) = 1 := by simp [jump]
lemma jump_trans (σ τ : GalC) :
    X.jump (σ.trans τ) = X.jump τ * twist τ (X.jump σ) := by
  simp only [jump, twist_trans, twist_mul, twist_inv, mul_assoc, mul_inv_cancel_left]
lemma jump_symm (σ : GalC) :
    X.jump σ.symm = twist σ.symm (X.jump σ)⁻¹ := by
  simp [jump]
@[simp]
lemma jump_one : X.jump 1 = 1 := X.jump_refl
lemma jump_mul (σ τ : GalC) :
    X.jump (σ * τ) = X.jump σ * twist σ (X.jump τ) :=
  X.jump_trans τ σ
lemma jump_inv (σ : GalC) :
    X.jump σ⁻¹ = twist σ⁻¹ (X.jump σ)⁻¹ :=
  X.jump_symm σ
lemma P_mul_jump (σ : GalC) :
    X.P * X.jump σ = twist σ X.P := by
  rw [jump, mul_inv_cancel_left]
lemma changeFrames_jump {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) {σ : GalC} (hσ : Fixes σ K) :
    (X.changeFrames b d).jump σ = b * X.jump σ * b⁻¹ := by
  simp only [jump, changeFrames_P, twist_mul, twist_inv, hd _ hσ, hb _ (.rat _),
    _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
lemma changeFrames_gen {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) (i : Gen K I) :
    (X.changeFrames b d).gen i = b * X.gen i * b⁻¹ := by
  cases i with
  | inl _ => rfl
  | inr σ => exact X.changeFrames_jump hb hd σ.property
public def Gen.res (hKL : K ≤ L) (r : J → I) : Gen L J → Gen K I :=
  Sum.map r (fun σ => ⟨σ, σ.property.weaken hKL⟩)
@[simp]
lemma Gen.res_inl (hKL : K ≤ L) (r : J → I) (j : J) :
    Gen.res hKL r (.inl j) = .inl (r j) := rfl
@[simp]
lemma Gen.res_inr (hKL : K ≤ L) (r : J → I) (σ : {σ : GalC // Fixes σ L}) :
    Gen.res hKL r (.inr σ) = .inr ⟨σ, σ.property.weaken hKL⟩ := rfl
lemma restrict_gen (hKL : K ≤ L) (r : J → I) (i : Gen L J) :
    (X.restrict L r).gen i = X.gen (Gen.res hKL r i) := by
  cases i <;> rfl
public structure Reads (r : Gen K I → J) (U : RSys L J n) (X : RSys K I n) : Prop where
  read (i) : U.T (r i) = X.gen i
variable {X Y} {r : Gen K I → J} {U : RSys L J n} {V : RSys L J m}
namespace Reads
lemma inl (h : Reads r U X) (i) :
    U.T (r (.inl i)) = X.T i :=
  h.read (.inl i)
lemma inr (h : Reads r U X) (σ : GalC) (hσ : Fixes σ K) :
    U.T (r (.inr ⟨σ, hσ⟩)) = X.jump σ :=
  h.read (.inr ⟨σ, hσ⟩)
lemma group_le (h : Reads r U X) : X.group ≤ U.group :=
  X.group_minimal U.zClosed_group U.definedOver_group fun i =>
    h.read i ▸ U.T_mem_group (r i)
lemma trivialSys :
    Reads r (trivialSys L J n) (trivialSys K I n) where
  read i := by rw [trivialSys_T, trivialSys_gen]
lemma unit :
    Reads r (unit L J) (unit K I) where
  read i := by rw [unit_T, unit_gen]
lemma sum (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.sum V) (X.sum Y) where
  read i := by rw [sum_T, sum_gen, h.read, h'.read]
lemma tens (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.tens V) (X.tens Y) where
  read i := by rw [tens_T, tens_gen, h.read, h'.read]
lemma dual (h : Reads r U X) :
    Reads r U.dual X.dual where
  read i := by rw [dual_T, dual_gen, h.read]
lemma eval (h : Reads r U X) (e : TensorExpr) :
    Reads r (U.eval e) (X.eval e) where
  read i := by rw [eval_T, eval_gen, h.read]
lemma reindex (h : Reads r U X) (e : n ≃ m) :
    Reads r (U.reindex e) (X.reindex e) where
  read i := by rw [reindex_T, reindex_gen, h.read]
lemma changeFrames (h : Reads r U X) {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) (d') :
    Reads r (U.changeFrames b d') (X.changeFrames b d) where
  read i := by rw [changeFrames_T, changeFrames_gen _ hb hd, h.read]
variable {M : IntermediateField ℚ ℂ} {A : Type*}
lemma restrict (h : Reads r U X) (hKM : K ≤ M) (s : A → I) :
    Reads (r ∘ Gen.res hKM s) U (X.restrict M s) where
  read i := by rw [restrict_gen _ hKM, Function.comp_apply, h.read]
lemma trans {s : Gen M A → I} {Y : RSys M A n}
    (h : Reads r U X) (h' : Reads s X Y) :
    Reads (fun i => r (.inl (s i))) U Y where
  read i := (h.inl _).trans (h'.read i)
lemma restrict_iff (M : IntermediateField ℚ ℂ) (s : A → J) (r : Gen K I → A) :
    Reads r (U.restrict M s) X ↔ Reads (s ∘ r) U X :=
  ⟨fun h => ⟨h.read⟩, fun h => ⟨h.read⟩⟩
lemma congr_T {W : RSys M A n} {s : Gen K I → A} (h : Reads r U X)
    (hw : ∀ i, W.T (s i) = U.T (r i)) :
    Reads s W X where
  read i := (hw i).trans (h.read i)
end Reads
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.RectField
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
open MatrixApprox
variable {l m n p R K : Type*} [CommRing R] [Field K]
section
lemma basisMap_toMatrix [DecidableEq n] (e : n ≃ m) :
    basisMap R e = e.symm.toPEquiv.toMatrix := by
  classical
  ext i j
  simp only [basisMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, e.symm_apply_eq]
lemma msq_basisMap [Fintype m] [Fintype p] (e : m ≃ l) (d : n ≃ p)
    (A : Matrix m n R) :
    basisMap R e * A = reindex e d A * basisMap R d := by
  rw [basisMap_mul, mul_basisMap]
  ext
  simp
lemma msq_glReindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : n ≃ m) (a : GL n R) :
    basisMap R e * a.val = (glReindex e a).val * basisMap R e :=
  msq_basisMap e e _
variable [Fintype m]
lemma basisMap_transpose_mulVec (f : n → m) (v : m → R) :
    (basisMap R f)ᵀ *ᵥ v = v ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, basisMap_apply]
lemma basisMap_mulVec_equiv (e : m ≃ n) (v : m → R) :
    basisMap R e *ᵥ v = v ∘ e.symm := by
  simpa only [basisMap_transpose, Equiv.symm_symm] using basisMap_transpose_mulVec e.symm v
lemma basisMap_symm_mul [DecidableEq n] (e : n ≃ m) :
    basisMap R e.symm * basisMap R e = 1 := by
  rw [← basisMap_transpose, basisMap_left_inv e.injective]
lemma basisMap_mul_symm [DecidableEq n] (e : m ≃ n) :
    basisMap R e * basisMap R e.symm = 1 :=
  basisMap_symm_mul e.symm
lemma mbij_basisMap [Fintype n] (e : m ≃ n) :
    Bijective (basisMap R e).mulVec := by
  classical
  exact ⟨minj_of_leftInverse (basisMap_symm_mul e),
    msurj_of_rightInverse (basisMap_mul_symm e)⟩
end
variable [Fintype m] [Fintype n]
lemma minj_transpose {A : Matrix m n K} :
    Injective Aᵀ.mulVec ↔ Surjective A.mulVec := by
  rw [injective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_transpose]
lemma msurj_transpose {A : Matrix m n K} :
    Surjective Aᵀ.mulVec ↔ Injective A.mulVec :=
  (minj_transpose (A := Aᵀ)).symm
lemma minj_iff_leftInverse [DecidableEq n] {A : Matrix m n K} :
    Injective A.mulVec ↔ ∃ B : Matrix n m K, B * A = 1 := by
  refine ⟨?_, fun ⟨_, h⟩ => minj_of_leftInverse h⟩
  rw [← msurj_transpose, mulVec_surjective_iff_exists_right_inverse]
  rintro ⟨C, hC⟩
  exact ⟨Cᵀ, by simpa using congrArg transpose hC⟩
section
variable [Fintype l] [Fintype p]
variable {A : Matrix m n K} {B : Matrix l p K}
lemma minj_kronecker (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (A ⊗ₖ B).mulVec := by
  rw [injective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma msurj_kronecker (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (A ⊗ₖ B).mulVec := by
  rw [surjective_mulVec_iff_rank] at *
  rw [rank_kronecker, hA, hB, Fintype.card_prod]
lemma mbij_kronecker (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (A ⊗ₖ B).mulVec :=
  ⟨minj_kronecker hA.1 hB.1, msurj_kronecker hA.2 hB.2⟩
end
section
variable [Fintype p] {A : Matrix l n R} {B : Matrix m p R}
omit [Fintype m]
lemma fromBlocks_mulVec_eq (A : Matrix l n R) (B : Matrix m p R) :
    (fromBlocks A 0 0 B).mulVec =
      vecSumEquiv l m R ∘ Prod.map A.mulVec B.mulVec ∘ (vecSumEquiv n p R).symm := by
  funext x
  obtain ⟨w, rfl⟩ := (vecSumEquiv n p R).surjective x
  rw [Function.comp_apply, Function.comp_apply, LinearEquiv.symm_apply_apply]
  exact fromBlocks_mulVec_vecSumEquiv ..
lemma minj_sum (hA : Injective A.mulVec) (hB : Injective B.mulVec) :
    Injective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).injective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.injective)
lemma msurj_sum (hA : Surjective A.mulVec) (hB : Surjective B.mulVec) :
    Surjective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).surjective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.surjective)
lemma mbij_sum (hA : Bijective A.mulVec) (hB : Bijective B.mulVec) :
    Bijective (fromBlocks A 0 0 B).mulVec := by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).bijective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.bijective)
end
open Module (finrank)
lemma exists_minj_range (S : Submodule K (m → K)) (h : finrank K S = Fintype.card n) :
    ∃ A : Matrix m n K, Injective A.mulVec ∧ A.mulVecLin.range = S := by
  classical
  let e := LinearEquiv.ofFinrankEq (R := K) (n → K) S (by rw [Module.finrank_pi, h])
  obtain ⟨A, hA⟩ := toLin'.surjective (S.subtype.comp e.toLinearMap)
  refine ⟨A, ?_, ?_⟩
  · change Injective (toLin' A)
    rw [hA]
    exact S.subtype_injective.comp e.injective
  · rw [← toLin'_apply', hA,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]
lemma minj_exists_rows_unit [DecidableEq n] {A : Matrix m n K} (h : Injective A.mulVec) :
    ∃ f : n ↪ m, IsUnit (A.submatrix f id) := by
  obtain ⟨f, hf⟩ := A.exists_independent_rows ((injective_mulVec_iff_rank A).mp h).ge
  exact ⟨f, linearIndependent_rows_iff_isUnit.mp hf⟩
lemma exists_mat_pivot [DecidableEq n] (S : Submodule K (m → K))
    (h : finrank K S = Fintype.card n) :
    ∃ (A : Matrix m n K) (f : n ↪ m),
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1 := by
  obtain ⟨B, hi, rfl⟩ := exists_minj_range S h
  obtain ⟨f, u, hu⟩ := minj_exists_rows_unit hi
  refine ⟨B * (u⁻¹).val, f, minj_mul hi (minj_gl _),
    mat_range_mul_of_surjective (msurj_gl _), ?_⟩
  change B.submatrix f id * (u⁻¹).val = 1
  rw [← hu, Units.mul_inv]
omit [Fintype m] in
lemma mat_pivot_unique [DecidableEq n] {f : n → m} {A B : Matrix m n R}
    (hA : A.submatrix f id = 1) (hB : B.submatrix f id = 1)
    (h : A.mulVecLin.range ≤ B.mulVecLin.range) : A = B := by
  obtain ⟨C, rfl⟩ := mat_range_lift h
  change B.submatrix f id * C = 1 at hA
  rw [hB, Matrix.one_mul] at hA
  rw [hA, Matrix.mul_one]
lemma finrank_glSub [DecidableEq n] (g : GL n K) (S : Submodule K (n → K)) :
    finrank K (glSub g S) = finrank K S :=
  (LinearEquiv.finrank_map_eq (glLinear g) S)
public def dotPerp (S : Submodule R (n → R)) : Submodule R (n → R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)
lemma dotPerp_eq_comap [DecidableEq n] (S : Submodule R (n → R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap := rfl
section
variable {S T : Submodule R (n → R)}
lemma mem_dotPerp {v : n → R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _
lemma dotPerp_anti (h : S ≤ T) : dotPerp T ≤ dotPerp S :=
  fun _ hv => mem_dotPerp.mpr fun _ hw => mem_dotPerp.mp hv _ (h hw)
lemma le_dotPerp_of_le_dotPerp (h : T ≤ dotPerp S) : S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)
lemma le_dotPerp : S ≤ dotPerp T ↔ T ≤ dotPerp S :=
  ⟨le_dotPerp_of_le_dotPerp, le_dotPerp_of_le_dotPerp⟩
lemma le_dotPerp_dotPerp (S : Submodule R (n → R)) : S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl
lemma dotPerp_sup (S T : Submodule R (n → R)) :
    dotPerp (S ⊔ T) = dotPerp S ⊓ dotPerp T := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, sup_le_iff, le_inf_iff]
  exact and_congr le_dotPerp le_dotPerp
lemma dotPerp_iSup {ι : Sort*} (S : ι → Submodule R (n → R)) :
    dotPerp (⨆ i, S i) = ⨅ i, dotPerp (S i) := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp, iSup_le_iff, le_iInf_iff]
  exact forall_congr' fun _ => le_dotPerp
lemma dotPerp_bot : dotPerp (⊥ : Submodule R (n → R)) = ⊤ :=
  top_unique (le_dotPerp_of_le_dotPerp bot_le)
lemma dotPerp_top : dotPerp (⊤ : Submodule R (n → R)) = ⊥ := by
  classical
  refine bot_unique fun v hv => ?_
  change v = 0
  funext i
  simpa using mem_dotPerp.mp hv (Pi.single i 1) trivial
lemma dotPerp_map (S : Submodule R (n → R)) (A : Matrix m n R) :
    dotPerp (S.map A.mulVecLin) = (dotPerp S).comap Aᵀ.mulVecLin := by
  ext v
  rw [mem_dotPerp, Submodule.mem_comap, mem_dotPerp, mulVecLin_apply]
  simp only [transpose_mulVec_dotProduct]
  refine ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, ?_⟩
  rintro h _ ⟨w, hw, rfl⟩
  exact h w hw
lemma dotPerp_range (A : Matrix m n R) :
    dotPerp A.mulVecLin.range = Aᵀ.mulVecLin.ker := by
  rw [← Submodule.map_top, dotPerp_map, dotPerp_top, Submodule.comap_bot]
lemma dotPerp_glSub [DecidableEq n] (g : GL n R) (S : Submodule R (n → R)) :
    dotPerp (glSub g S) = glSub (glDual g) (dotPerp S) := by
  rw [glSub_eq_map, dotPerp_map, glSub_eq_comap, glDual_inv_val]
lemma MatStable.dotPerp_transpose {A : Matrix n n R} (h : MatStable A S) :
    MatStable Aᵀ (dotPerp S) := by
  rw [matStable_iff_le_comap, ← dotPerp_map]
  exact dotPerp_anti h.map_le
lemma MatStable.dotPerp_dual [DecidableEq n] {g : GL n R} (h : MatStable g.val S) :
    MatStable (glDual g).val (dotPerp S) :=
  h.inv.dotPerp_transpose
end
lemma finrank_add_finrank_dotPerp (S : Submodule K (n → K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n := by
  classical
  rw [dotPerp_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]
@[simp]
lemma dotPerp_dotPerp (S : Submodule K (n → K)) : dotPerp (dotPerp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)), finrank_add_finrank_dotPerp,
    add_comm, finrank_add_finrank_dotPerp]
lemma dotPerp_injective : Injective (dotPerp (R := K) (n := n)) :=
  Function.Involutive.injective dotPerp_dotPerp
lemma dotPerp_le_iff {S T : Submodule K (n → K)} :
    dotPerp S ≤ dotPerp T ↔ T ≤ S := by rw [le_dotPerp, dotPerp_dotPerp]
lemma dotPerp_inf (S T : Submodule K (n → K)) :
    dotPerp (S ⊓ T) = dotPerp S ⊔ dotPerp T := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_sup, dotPerp_dotPerp, dotPerp_dotPerp]
lemma dotPerp_iInf {ι : Sort*} (S : ι → Submodule K (n → K)) :
    dotPerp (⨅ i, S i) = ⨆ i, dotPerp (S i) := by
  apply dotPerp_injective
  simp only [dotPerp_iSup, dotPerp_dotPerp]
lemma dotPerp_comap (S : Submodule K (m → K)) (A : Matrix m n K) :
    dotPerp (S.comap A.mulVecLin) = (dotPerp S).map Aᵀ.mulVecLin := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_map, dotPerp_dotPerp, transpose_transpose]
lemma dotPerp_ker (A : Matrix m n K) :
    dotPerp A.mulVecLin.ker = Aᵀ.mulVecLin.range := by
  apply dotPerp_injective
  rw [dotPerp_dotPerp, dotPerp_range, transpose_transpose]
lemma mat_ker_le_iff_exists_mul [Fintype l]
    {B : Matrix m n K} {C : Matrix l n K} :
    B.mulVecLin.ker ≤ C.mulVecLin.ker ↔ ∃ A : Matrix l m K, A * B = C := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← dotPerp_le_iff, dotPerp_ker, dotPerp_ker] at h
    obtain ⟨A, hA⟩ := mat_range_lift h
    exact ⟨Aᵀ, by simpa using congrArg transpose hA⟩
  · rintro ⟨A, rfl⟩
    exact mat_le_ker_mul ..
open Function (Exact)
lemma mat_exact_iff {A : Matrix m n R} {B : Matrix l m R} :
    Exact A.mulVec B.mulVec ↔ B.mulVecLin.ker = A.mulVecLin.range :=
  LinearMap.exact_iff (f := A.mulVecLin) (g := B.mulVecLin)
lemma mat_exact_mul {A : Matrix m n R} {B : Matrix l m R} (h : Exact A.mulVec B.mulVec) :
    B * A = 0 :=
  (mat_range_le_ker ..).mp (mat_exact_iff.mp h).ge
lemma mat_exact_transpose [Fintype l] {A : Matrix m n K} {B : Matrix l m K} :
    Exact Bᵀ.mulVec Aᵀ.mulVec ↔ Exact A.mulVec B.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← dotPerp_range, ← dotPerp_ker,
    dotPerp_injective.eq_iff, eq_comm]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.WeightDefs
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped ComplexOrder
public def weilParam : HT :=
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  (i, -i)
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (h : HT → I)
public def PureWeight (w : ℤ) : Prop :=
  ∀ z : ℂˣ, X.T (h (z, z)) = (z ^ w) • 1
public structure GoodWeights : Prop where
  mhs : X.IsMHS h
  isSub_W (w : ℤ) : X.IsSub (X.W h w)
public structure Mixed (p : ℤ → Pred K I) : Prop extends X.GoodWeights h where
  prop {w : ℤ} {a : Type} [DecidableEq a] [Fintype a] [Nonempty a] {Y : RSys K I a}
    (hs : Y.Subquotient X) (hw : Y.PureWeight h w) : p w Y
public structure IsPolarization (i : I) (target : RSys K I Unit)
    (B : Matrix n n ℂ) : Prop where
  isHom : X.IsHom (X.dual.lineTwist target) B
  posDef : (B * (X.T i).val).PosDef
public def Polarizable (i : I) (target : RSys K I Unit) : Prop :=
  ∃ B, X.IsPolarization i target B
public def TateAction (t : RSys K I Unit) (h : HT → I) : Prop :=
  ∀ z, gl1 (t.T (h z)) = (z.1 * z.2)⁻¹
variable {X h} {w w' : ℤ} {t : RSys K I Unit}
variable {Y : RSys K I m}
lemma IsPolarization.isUnit {i : I} {B} (hB : X.IsPolarization i t B) : IsUnit B := by
  simpa only [Units.mul_inv_cancel_right] using
    hB.posDef.isUnit.mul (X.T i)⁻¹.isUnit
lemma IsPolarization.pos {i : I} {B} (hB : X.IsPolarization i t B)
    {x : n → ℂ} (hx : x ≠ 0) : 0 < star x ⬝ᵥ (B *ᵥ ((X.T i).val *ᵥ x)) := by
  rw [mulVec_mulVec]
  exact hB.posDef.dotProduct_mulVec_pos hx
lemma TateAction.pureWeight (ht : t.TateAction h) : t.PureWeight h (-2) := by
  intro z
  apply gl1.injective
  rw [ht, gl1_smul, map_one, mul_one, _root_.zpow_neg, zpow_ofNat, sq]
lemma TateAction.weil (ht : t.TateAction h) : t.T (h weilParam) = 1 := by
  apply gl1.injective
  rw [map_one, ht, inv_eq_one]
  apply Units.ext
  change Complex.I * -Complex.I = 1
  rw [mul_neg, Complex.I_mul_I, neg_neg]
lemma pureWeight_iff_mulVec :
    X.PureWeight h w ↔
      ∀ z : ℂˣ, ∀ x, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w) • x := by
  refine forall_congr' fun z => ?_
  rw [Units.ext_iff, ext_iff_mulVec, gl_smul_val, Units.val_one, Units.val_zpow_eq_zpow_val]
  simp_rw [smul_mulVec, one_mulVec]
lemma PureWeight.of_mono (hy : Y.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z x
  apply hi
  rw [mulVec_mulVec, hf.comm, ← mulVec_mulVec, hy, mulVec_smul]
lemma PureWeight.of_epi (hx : X.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hs : Function.Surjective f.mulVec) : Y.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z y
  obtain ⟨x, rfl⟩ := hs y
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, hx, mulVec_smul]
lemma PureWeight.subquotient (hy : Y.PureWeight h w) (hs : X.Subquotient Y) :
    X.PureWeight h w := by
  obtain ⟨_, _, _, _, hf, hi, hg, hsurj⟩ := hs
  exact (hy.of_mono hf hi).of_epi hg hsurj
variable (K h) in
lemma unit_pureWeight : (unit K I).PureWeight h 0 := by
  intro z
  rw [zpow_zero, one_smul, unit_T]
lemma PureWeight.sum (hx : X.PureWeight h w) (hy : Y.PureWeight h w) :
    (X.sum Y).PureWeight h w := by
  intro z
  rw [sum_T, hx, hy, glSum_smul, Prod.mk_one_one, map_one]
lemma PureWeight.tens (hx : X.PureWeight h w) (hy : Y.PureWeight h w') :
    (X.tens Y).PureWeight h (w + w') := by
  intro z
  rw [tens_T, hx, hy, glTens_smul_left, glTens_smul_right, Prod.mk_one_one,
    map_one, _root_.zpow_add, mul_smul]
lemma PureWeight.dual (hx : X.PureWeight h w) : X.dual.PureWeight h (-w) := by
  intro z
  rw [dual_T, hx, glDual_smul, map_one, _root_.zpow_neg]
lemma PureWeight.reindex (hx : X.PureWeight h w) (e : n ≃ m) :
    (X.reindex e).PureWeight h w := by
  intro z
  rw [reindex_T, hx, glReindex_smul, map_one]
lemma PureWeight.lineTwist (hx : X.PureWeight h w) (ht : t.PureWeight h w') :
    (X.lineTwist t).PureWeight h (w + w') := by
  rw [lineTwist_eq_tens]
  exact (hx.tens ht).reindex _
lemma PureWeight.linePow (ht : t.PureWeight h w) (a : ℤ) :
    (t.linePow a).PureWeight h (w * a) := by
  intro z
  rw [linePow_T, ht, gl_smul_zpow, _root_.one_zpow, _root_.zpow_mul]
lemma PureWeight.tateTwist (hx : X.PureWeight h w) (ht : t.TateAction h)
    (a : ℤ) : (X.tateTwist t a).PureWeight h (w - 2 * a) := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact hx.lineTwist (ht.pureWeight.linePow a)
lemma PureWeight.eq_of_act (hx : X.PureWeight h w) {x : n → ℂ} (hne : x ≠ 0)
    (ha : ∀ z : ℂˣ, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w') • x) : w = w' := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  have he : (2 : ℂ) ^ w = 2 ^ w' :=
    smul_left_injective ℂ hne ((pureWeight_iff_mulVec.mp hx z x).symm.trans (ha z))
  exact (zpow_right_strictMono₀ one_lt_two).injective he
lemma PureWeight.unique [Nonempty n] (hx : X.PureWeight h w) (hx' : X.PureWeight h w') :
    w = w' :=
  hx.eq_of_act (one_ne_zero : (1 : n → ℂ) ≠ 0) (fun z => pureWeight_iff_mulVec.mp hx' z _)
lemma PureWeight.hodgePiece_eq_bot (hx : X.PureWeight h w) {i : ℤ × ℤ}
    (hne : w ≠ i.1 + i.2) : X.hodgePiece h i = ⊥ := by
  refine eq_bot_iff.mpr fun x hx' => ?_
  rw [Submodule.mem_bot]
  by_contra hxx
  refine hne (hx.eq_of_act hxx fun z => ?_)
  rw [mem_hodgePiece.mp hx', hodgeChar_apply, _root_.zpow_add₀ z.ne_zero]
lemma PureWeight.W_eq_bot (hx : X.PureWeight h w) (hlt : w' < w) :
    X.W h w' = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun _ hi => (hx.hodgePiece_eq_bot (hi.trans_lt hlt).ne').le)
lemma PureWeight.W_eq_top_of_exhaustive (hx : X.PureWeight h w)
    (hw : ⨆ i, X.hodgePiece h i = ⊤) : X.W h w = ⊤ := by
  refine top_unique ?_
  rw [← hw]
  refine iSup_le fun i => ?_
  by_cases he : w = i.1 + i.2
  · rw [he]
    exact X.hodgePiece_le_W h i
  · rw [hx.hodgePiece_eq_bot he]
    exact bot_le
lemma pureWeight_of_W (hlo : X.W h (w - 1) = ⊥) (hhi : X.W h w = ⊤) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec]
  intro z
  suffices ⊤ ≤ Module.End.eigenspace (X.T (h (z, z))).val.mulVecLin ((z : ℂ) ^ w) from
    fun _ => Module.End.mem_eigenspace_iff.mp (this trivial)
  rw [← hhi]
  refine iSup₂_le fun i hi => ?_
  rcases hi.eq_or_lt with he | hlt
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, ← he, zpow_add₀ z.ne_zero]
    exact mem_hodgePiece.mp hx (z, z)
  · exact le_trans (X.hodgePiece_le_W h i) <| le_trans
      (X.mono_W h (Int.le_sub_one_of_lt hlt))
      (hlo.trans_le bot_le)
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- Exponential.Displacement.Probes
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
variable {k : Type} [Field k] {l : ℕ}
public structure Good (z : Coord ι ν → k) : Prop where
  d_ne : aeval z H.d ≠ 0
  unit : IsUnit (H.c.map (aeval z))
  surj : Function.Surjective (vecMul · (bFrame H.fstLane (H.c.map (aeval z))))
public def pointRow {α : Type*} (J : ℕ) (z : Coord ι ν → k) :
    (α → k) →ₗ[k] (α × Mon (Coord ι ν) J → k) where
  toFun v im := v im.1 * evalVec J z im.2
  map_add' v w := by funext; exact add_mul ..
  map_smul' c v := by funext; exact mul_assoc ..
omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
lemma pointRow_apply {α : Type*} (z : Coord ι ν → k) (v : α → k) (i : α)
    (m : Mon (Coord ι ν) J) :
    pointRow J z v (i,m) = v i * evalVec J z m := rfl
public structure Sample (pt : Mon (Coord ι ν) J → Coord ι ν → k) : Prop where
  good (j) : H.Good (pt j)
  basis : ∃ b : Module.Basis (Mon (Coord ι ν) J) k (Mon (Coord ι ν) J → k),
    ∀ j, b j = evalVec J (pt j)
variable {pt : Mon (Coord ι ν) J → Coord ι ν → k} {z : Coord ι ν → k}
lemma Sample.expand {α : Type*} {H : Witness G x y} (hs : H.Sample pt)
    (r : α × Mon (Coord ι ν) J → k) :
    ∃ v : Mon (Coord ι ν) J → α → k, ∑ j, pointRow J (pt j) (v j) = r := by
  obtain ⟨b,hb⟩ := hs.basis
  refine ⟨fun j i => b.repr (fun m => r (i,m)) j, ?_⟩
  funext im
  rcases im with ⟨i,m⟩
  rw [Finset.sum_apply]
  simp only [pointRow_apply, ← hb]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using congrFun (b.sum_repr (fun m => r (i,m))) m
public def chiSet (J N : ℕ) : Finset (H.Space J N) :=
  {none} ×ˢ Finset.univ
lemma card_chiSet :
    (H.chiSet J N).card =
    H.e * Fintype.card (Mon (Coord ι ν) (H.deg J N)) := by
  simp [chiSet, Track]
public def pullA (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgA J → k) :=
  vecMulLinear <| (H.matA J N l).map (Int.castRingHom k)
public def pullB (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgB J → k) :=
  vecMulLinear <| (H.matB J N l).map (Int.castRingHom k)
lemma pullB_zero (r : H.Space J N → k) (h : ∀ w, w ∉ H.chiSet J N → r w = 0) :
    H.pullB J N l r = 0 := by
  funext p
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : w ∈ H.chiSet J N
  · rcases w with ⟨t,a⟩
    simp [chiSet] at hw
    subst t
    exact mul_eq_zero_of_right _ (Int.cast_zero)
  · exact mul_eq_zero_of_left (h w hw) _
public def Reachable (N l : ℕ) (u : H.ArgA J → k) : Prop :=
  ∃ r, (∀ w, w ∉ H.chiSet J N → r w = 0) ∧ H.pullA J N l r = u
public def defect (z : Coord ι ν → k) : (Fin (H.e+1) → k) →ₗ[k] k where
  toFun v := v (Fin.last _) - ((v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.u)) / aeval z H.d
  map_add' v w := by
    rw [Pi.add_apply, show (v+w) ∘ Fin.castSucc = v ∘ Fin.castSucc + w ∘ Fin.castSucc from rfl,
      add_dotProduct, add_div]
    ring
  map_smul' c v := by
    rw [Pi.smul_apply, show (c • v) ∘ Fin.castSucc = c • (v ∘ Fin.castSucc) from rfl,
      smul_dotProduct]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring
private lemma findRow (hz : H.Good z) (N l : ℕ) (w : Fin H.e → k) :
    ∃ b, (aeval z H.d ^ (N-l+1)) • (b ᵥ* (H.c.map (aeval z) ^ l)) = w := by
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr (hz.unit.pow l)
    ((aeval z H.d ^ (N-l+1))⁻¹ • w)
  beta_reduce at hb
  exact ⟨b, by rw [hb, smul_inv_smul₀ (pow_ne_zero _ hz.d_ne)]⟩
lemma reachable_of_defect (J : ℕ) (hz : H.Good z) (hl : l ≤ N)
    (v : Fin (H.e+1) → k) (h : H.defect z v = 0) :
    H.Reachable N l (pointRow J z v) := by
  obtain ⟨b,hb⟩ := H.findRow hz N l (v ∘ Fin.castSucc)
  refine ⟨H.tagRow (H.probe z b) 0 0, ?_, ?_⟩
  · rintro ⟨(_|j|j),p⟩ hw
    · simp [chiSet] at hw
    all_goals rfl
  · funext p
    rcases p with ⟨i,m⟩
    rw [pullA, vecMulLinear_apply, row_matA, probe_dot_column _ hl, pointRow_apply]
    simp only [Pi.zero_apply, zero_dotProduct, ite_self, Finset.sum_const_zero, add_zero]
    congr 1
    apply (mul_right_cancel₀ hz.d_ne)
    have HH : (v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.seed i) = v i * aeval z H.d := by
      induction i using Fin.lastCases with
      | last => rw [seed_top]; exact ((eq_div_iff hz.d_ne).mp (sub_eq_zero.mp h)).symm
      | cast j => rw [aeval_seed_low, dotProduct_single]; rfl
    rw [← HH, ← hb, smul_dotProduct, smul_eq_mul, pow_succ]
    ring
public def topLane : Fin (H.e+1) → k := Pi.single (Fin.last _) 1
lemma defect_topLane : H.defect z H.topLane = 1 := by
  have hc : H.topLane ∘ Fin.castSucc = (0 : Fin H.e → k) := by
    funext j
    simp [topLane]
  change (_ : k) - (_ : k) = _
  rw [hc, zero_dotProduct, zero_div, sub_zero, topLane, Pi.single_eq_same]
private lemma defect_single (i : Fin H.e) :
    H.defect z (Pi.single i.castSucc 1) = -(aeval z (H.u i) / aeval z H.d) := by
  have hc : (Pi.single i.castSucc 1) ∘ Fin.castSucc = (Pi.single i 1 : Fin H.e → k) := by
    funext j
    simp [Pi.single_apply]
  change (_ : k) - (_ : k) = _
  rw [hc, single_dotProduct, one_mul]
  simp
public def oblique (z : Coord ι ν → k) (i : Fin H.e) : Fin (H.e+1) → k :=
  Pi.single i.castSucc 1 + (aeval z (H.u i) / aeval z H.d) • H.topLane
lemma reachable_oblique (J : ℕ) (hz : H.Good z) (hl : l ≤ N) (i : Fin H.e) :
    H.Reachable N l (pointRow J z (H.oblique z i)) := by
  apply H.reachable_of_defect J hz hl
  rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul, mul_one,
      neg_add_cancel]
lemma reachable_shift (J N : ℕ) (i : Fin H.e) {z z' : Coord ι ν → k} (hz' : H.Good z')
    (h : aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d) :
    ∃ a : k, ∀ l ≤ N, H.Reachable N l
      (pointRow J z' H.topLane + a • pointRow J z' (H.oblique z i)) := by
  have hn : H.defect z' (H.oblique z i) ≠ 0 := by
    rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul,
      mul_one, add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr h
  use -(H.defect z' (H.oblique z i))⁻¹
  intro l hl
  rw [← map_smul, ← map_add]
  apply H.reachable_of_defect J hz' hl
  rw [map_add, defect_topLane, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hn]
  exact add_neg_cancel 1
lemma reachable_fill (hs : H.Sample pt) (hl : l ≤ N) (r : H.ArgA J → k) :
    ∃ t : Mon (Coord ι ν) J → k,
      H.Reachable N l (r - ∑ j, t j • pointRow J (pt j) H.topLane) := by
  obtain ⟨v,rfl⟩ := hs.expand r
  let t j := H.defect (pt j) (v j)
  refine ⟨t, ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hp (j) :
      H.Reachable N l (pointRow J (pt j) (v j) - t j • pointRow J (pt j) H.topLane) := by
    rw [← map_smul, ← map_sub]
    apply H.reachable_of_defect J (hs.good j) hl
    rw [map_sub, map_smul, defect_topLane, smul_eq_mul, mul_one, sub_self]
  choose u hu he using hp
  refine ⟨∑ j, u j, ?_, by simp only [map_sum, he]⟩
  intro w hw
  simp only [Finset.sum_apply, hu _ _ hw, Finset.sum_const_zero]
private lemma pull_top (J : ℕ) (hz : H.Good z) (hl : l ≤ N) :
    pointRow J z H.topLane ∈ LinearMap.range (H.pullA J N l) := by
  have := H.e_pos
  let j : Fin H.e := ⟨H.e-1, by omega⟩
  obtain ⟨b,hb⟩ := H.findRow hz N l (fun _ => 1)
  refine ⟨H.tagRow 0 (Pi.single j (H.probe z b)) 0, ?_⟩
  funext p
  rcases p with ⟨i,m⟩
  rw [pullA, vecMulLinear_apply, row_matA, zero_dotProduct, zero_add, pointRow_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, topLane]
    induction i using Fin.lastCases with
    | last =>
      have hd : H.diff (Fin.last _) j = 0 := Fin.ext (by simp [diff, j])
      rw [Fin.val_last, if_pos j.isLt, hd, probe_dot_zero _ hl, Pi.single_eq_same]
      exact congrArg (· * evalVec J z m) (congrFun hb H.fstLane)
    | cast i =>
      rw [if_neg (by simp [j]; omega)]
      simp
  · intro i _ h
    rw [Pi.single_eq_of_ne h, zero_dotProduct, ite_self]
lemma surj_pullA (hs : H.Sample pt) (hl : l ≤ N) :
    Function.Surjective (H.pullA (k:=k) J N l) := by
  intro r
  obtain ⟨t,v,-,hv⟩ := H.reachable_fill hs hl r
  change r ∈ LinearMap.range (H.pullA J N l)
  rw [← (eq_sub_iff_add_eq.mp hv)]
  exact add_mem (LinearMap.mem_range_self _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (H.pull_top J (hs.good j) hl))
private lemma solveShifted {e : ℕ} (i : Fin e) {C : Matrix (Fin e) (Fin e) k}
    (hc : IsUnit C) (hf : Function.Surjective (vecMul · (bFrame i C)))
    (l : ℕ) (v : Fin (2*e) → k) :
    ∃ p q : Fin e → k, ∀ a,
      -((l+a.val : ℕ) : k) * ((p ᵥ* (C ^ (l+a.val))) i) +
        (q ᵥ* (C ^ (l+a.val))) i = v a := by
  obtain ⟨w,hw⟩ := hf v
  let p₀ := w ∘ Sum.inr
  let q₀ := w ∘ Sum.inl
  obtain ⟨p,hp⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) p₀
  obtain ⟨q,hq⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) (q₀ + (l:k) • p₀)
  beta_reduce at hp hq hw
  refine ⟨p,q,fun a => ?_⟩
  have hv : (q₀ ᵥ* (C ^ a.val)) i + (- (a.val:k)) * ((p₀ ᵥ* (C ^ a.val)) i) = v a := by
    rw [← hw]
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, bFrame, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [pow_add, ← vecMul_vecMul, hp, ← vecMul_vecMul, hq, add_vecMul, smul_vecMul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, ← hv]
  ring
private lemma pullB_point (J : ℕ) (hz : H.Good z)
    (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N) (v : Fin (2*H.e) → Fin H.e → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = pointRow J z (v a) := by
  choose p q hpq using fun i =>
    solveShifted H.fstLane hz.unit hz.surj l
      (fun a => v a i / (aeval z H.d ^ (N-(l+a.val)+1)))
  refine ⟨H.tagRow 0 (fun i => H.probe z (p i)) (fun i => H.probe z (q i)), ?_⟩
  intro a
  funext im
  rcases im with ⟨i,m⟩
  rw [pullB, vecMulLinear_apply, row_matB, probe_dot_zero _ (hl a), probe_dot_zero _ (hl a),
    pointRow_apply, ← (eq_div_iff (pow_ne_zero _ hz.d_ne)).mp (hpq i a)]
  ring
lemma surj_pullB (hs : H.Sample pt) (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N)
    (r : Fin (2*H.e) → H.ArgB J → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = r a := by
  choose v hv using fun a => hs.expand (r a)
  choose u hu using fun j => H.pullB_point J (hs.good j) hl (fun a => v a j)
  refine ⟨∑ j, u j, fun a => ?_⟩
  rw [map_sum, ← hv]
  exact Finset.sum_congr rfl (fun j _ => hu j a)
public def frameIndex : Fin (2*H.e) ≃ (Fin H.e ⊕ Fin H.e) :=
  Fintype.equivOfCardEq (by simp [two_mul])
public def frameDet : MvPolynomial (Coord ι ν) ℤ :=
  ((bFrame H.fstLane H.c).submatrix H.frameIndex id).det
public def goodPoly : MvPolynomial (Coord ι ν) ℤ :=
  H.d * H.c.det * H.frameDet
lemma aeval_frameDet :
    aeval z H.frameDet =
      ((bFrame H.fstLane (H.c.map (aeval z))).submatrix H.frameIndex id).det := by
  let f := (aeval z (R:=ℤ)).toRingHom
  rw [show bFrame H.fstLane (H.c.map (aeval z)) = _ from bFrame_map _ _ f]
  exact RingHom.map_det f _
lemma goodPoly_ne : H.goodPoly ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (fun e => H.d_ne (by rw [e, map_zero])) H.det_ne)
  suffices aeval x H.frameDet ≠ 0 from fun e => this (by rw [e, map_zero])
  rw [aeval_frameDet, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit]
  intro r
  obtain ⟨v,hv⟩ := H.frame.surjective (r ∘ H.frameIndex.symm)
  refine ⟨v, funext fun i => ?_⟩
  exact (congrFun hv (H.frameIndex i)).trans (by simp)
lemma good_of_aeval_ne (h : aeval z H.goodPoly ≠ 0) : H.Good z := by
  have hdet : aeval z H.c.det = (H.c.map (aeval z)).det :=
    RingHom.map_det (aeval z (R:=ℤ)).toRingHom H.c
  rw [goodPoly, map_mul, map_mul, hdet, aeval_frameDet] at h
  obtain ⟨h,hf⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hd,hc⟩ := mul_ne_zero_iff.mp h
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det] at hc hf
  refine ⟨hd,hc,?_⟩
  intro r
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr hf r
  refine ⟨b ∘ H.frameIndex.symm, Eq.trans ?_ hb⟩
  funext i
  simp only [vecMul, dotProduct, Function.comp_apply, submatrix_apply, id_eq]
  rw [← H.frameIndex.sum_comp]
  simp
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- Exponential.Displacement.Schedule
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Probe Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
public abbrev Island := Option (Fin (2*H.e))
public abbrev Lane (i : H.Island) := Fin (i.elim (H.e+1) (fun _ => H.e))
public abbrev Key (_H : Witness G x y) (J : ℕ) := Mon (Coord ι ν) J
public abbrev Arg (J : ℕ) (i : H.Island) := H.Lane i × H.Key J
public structure Schedule where
  s : ℕ
  b : ℕ
  L : ℕ
  stride : ℕ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  J : ℕ
  N : ℕ
  le : L * stride + 2*H.e ≤ N
public def mat (J N l : ℕ) (i : H.Island) : Matrix (H.Space J N) (H.Arg J i) ℤ :=
  match i with
  | none => H.matA J N l
  | some _ => H.matB J N l
variable {H}
namespace Schedule
public noncomputable instance _inst_e4eb_nz_s_1 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.s := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_s
public noncomputable instance _inst_e4eb_nz_b_2 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.b := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_b
public noncomputable instance _inst_e4eb_nz_L_3 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.L := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_L
public noncomputable instance _inst_e4eb_nz_stride_4 : ∀ {ι ν : Type} [inst : Fintype.{0} ι] [inst_1 : DecidableEq.{1} ι] [inst_2 : Fintype.{0} ν] {G : Subgroup.{0} (Matrix.GeneralLinearGroup.{0, 0} ι ℂ)} {x : OAI.NumberTheory.Transcendence.Exponential.Displacement.Coord.{0, 0} ι ν → ℂ} {y : ℂ} {H : OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness G x y} (self : H.Schedule), NeZero.{0} self.stride := @_root_.OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness.Schedule.nz_stride
variable (S : H.Schedule)
public def time (i : H.Island) (k : Fin S.L) : ℕ :=
  k.val * S.stride + i.elim 0 (fun a => a.val + 1)
lemma time_le (i : H.Island) (k : Fin S.L) : S.time i k ≤ S.N := by
  apply le_trans _ S.le
  unfold time
  apply Nat.add_le_add (Nat.mul_le_mul_right _ k.isLt.le)
  cases i with
  | none => exact Nat.zero_le _
  | some a => exact a.isLt
lemma time_some (a : Fin (2*H.e)) (k : Fin S.L) :
    S.time (some a) k = (S.time none k + 1) + a.val := by
  simp [time]; omega
public abbrev board [DecidableEq ν] : Board where
  s := S.s
  b := S.b
  n := 1
  m := 1
  U := 1
  L := S.L
  stride := S.stride
  ib := 2*H.e
  r := 1
  c := 1
  I := H.Arg S.J
  W := H.Space S.J S.N
  M := H.Key S.J
  T i k := H.mat S.J S.N (S.time i k) i
  nz_ib := ⟨(Nat.mul_pos (by decide) H.e_pos).ne'⟩
  neI i := by
    have hl : 0 < i.elim (H.e+1) (fun _ => H.e) := by
      cases i
      · exact Nat.zero_lt_succ _
      · exact H.e_pos
    exact ⟨⟨⟨0,hl⟩,0⟩⟩
end Schedule
variable (H)
section Height
open scoped MvPolynomialNorm
private lemma column_bound {B : ℝ} (hb : 0 ≤ B)
    (hd : ‖H.d‖ ≤ B)
    (hc : ∀ i, ∑ j, ‖H.c i j‖ ≤ B)
    (hs : ∀ i j, ‖H.seed i j‖ ≤ B)
    {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : H.Key J) (p : H.Track J N) :
    ‖H.column N l i m p‖ ≤ B ^ (N+1) := by
  have hrun (k : ℕ) (r : Fin H.e) :
      ‖((H.c ^ k) *ᵥ H.seed i) r‖ ≤ B ^ (k+1) := by
    induction k generalizing r with
    | zero => simpa using hs i r
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ' B]
      apply le_trans _ (mul_le_mul_of_nonneg_right (hc r) (by positivity))
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)))
  rw [column, coeffVec_apply, runP]
  refine (MvPolynomial.norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
  rw [norm_monomial, norm_one, one_mul, show N+1 = (N-l)+(l+1) by omega, pow_add]
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hd _))
    (hrun _ _) (norm_nonneg _) (by positivity))
private lemma mat_bound_of_column {B : ℝ} (hb : 0 ≤ B) (l : ℕ)
    (h : ∀ i (m : H.Key J) p, ‖H.column N l i m p‖ ≤ B)
    (i : H.Island) (w : H.Space J N) (j : H.Arg J i) :
    ‖H.mat J N l i w j‖ ≤ ((l:ℝ)+1) * B := by
  have h0 : ‖(0:ℤ)‖ ≤ ((l:ℝ)+1) * B := by rw [norm_zero]; positivity
  have hle : B ≤ ((l:ℝ)+1) * B := le_mul_of_one_le_left hb (by simp)
  cases i with
  | none =>
    change ‖H.matA J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact (h _ _ _).trans hle
    · change ‖(if r.val < j.1.val then H.column N l (H.diff j.1 r) j.2 else 0) p‖ ≤ _
      split
      · exact (h _ _ _).trans hle
      · exact h0
    · exact h0
  | some a =>
    change ‖H.matB J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ)
        a' ((-(l : ℤ)) • H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Int.norm_natCast]
        exact mul_le_mul (by simp) (h _ _ _) (norm_nonneg _) (by positivity)
      · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ) a' (H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · exact (h _ _ _).trans hle
      · exact h0
lemma exists_mat_bound :
    ∃ A : ℕ, ∀ J N l, l ≤ N → ∀ i w j,
      |(H.mat J N l i w j : ℝ)| ≤ Real.exp (↑((N+1)*A) : ℝ) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖H.c i j‖)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun ij : Fin (H.e+1) × Fin H.e => ‖H.seed ij.1 ij.2‖)).bddAbove
  obtain ⟨a,ha⟩ := exists_nat_ge (max ‖H.d‖ (max c s))
  have hb := ha.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  use 1+a
  intro J N l hl i w j
  rw [← Int.norm_eq_abs]
  refine (H.mat_bound_of_column (by positivity) l
    (H.column_bound (Real.exp_pos a).le ((le_max_left ..).trans hb)
      (fun i => (hc ⟨i,rfl⟩).trans ((le_max_of_le_right (le_max_left ..)).trans hb))
      (fun i j => (hs ⟨(i,j),rfl⟩).trans ((le_max_of_le_right (le_max_right ..)).trans hb))
      hl) i w j).trans ?_
  · rw [mul_add, mul_one, Nat.cast_add, Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.add_one_le_exp l).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ_of_le hl))
end Height
private lemma choose_diff (n k b : ℕ) :
    (n+1) * ((n+b).choose k - n.choose k) ≤ (n+b).choose k * k * b := by
  cases k with
  | zero => simp
  | succ k =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, mul_add _ b 1, mul_one, add_comm (_ * b)]
      have h : (n+b+1).choose (k+1) - n.choose (k+1) =
          (n+b).choose k + ((n+b).choose (k+1) - n.choose (k+1)) := by
        rw [Nat.choose_succ_succ, Nat.add_sub_assoc]
        exact Nat.choose_le_choose _ (Nat.le_add_right ..)
      rw [h, mul_add]
      apply Nat.add_le_add
      · rw [← Nat.add_one_mul_choose_eq]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.choose_le_choose _ (Nat.le_succ _))))
private lemma choose_gap {n k b c : ℕ} (h : k * b * (c+1) ≤ n+1) :
    ((n+b).choose k - n.choose k) * c ≤ n.choose k := by
  have h1 : ((n+b).choose k - n.choose k) * (c+1) ≤ (n+b).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (choose_diff n k b)).trans ?_
    rw [mul_assoc _ k b, mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans_eq (mul_comm ..)
  rw [mul_add, mul_one] at h1
  omega
public def Grows (f : ℕ → ℕ) : Prop := ∃ A : ℕ, ∀ᶠ s in atTop, f s ≤ s^A
namespace Grows
lemma const (c : ℕ) : Grows (fun _ => c) :=
  ⟨1, (eventually_ge_atTop c).mono (by simp)⟩
lemma base : Grows (fun s => s) := ⟨1, by simp⟩
variable {f g : ℕ → ℕ}
lemma mono (hf : Grows f) (h : ∀ s, g s ≤ f s) : Grows g :=
  let ⟨A,hf⟩ := hf
  ⟨A,hf.mono fun s => le_trans (h s)⟩
lemma max' (hf : Grows f) (hg : Grows g) : Grows (fun s => max (f s) (g s)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use max a b
  filter_upwards [ha,hb,eventually_ge_atTop 1] with s hs ht hp
  exact max_le (hs.trans (Nat.pow_le_pow_right hp (le_max_left ..)))
    (ht.trans (Nat.pow_le_pow_right hp (le_max_right ..)))
lemma mul (hf : Grows f) (hg : Grows g) : Grows (fun s => f s * g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use a+b
  filter_upwards [ha,hb] with s hs ht
  rw [pow_add]
  exact Nat.mul_le_mul hs ht
lemma add (hf : Grows f) (hg : Grows g) : Grows (fun s => f s + g s) :=
  ((const 2).mul (hf.max' hg)).mono (by intro s; omega)
lemma pow (hf : Grows f) (k : ℕ) : Grows (fun s => f s ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf
lemma cardMon (hf : Grows f) (σ : Type) [Fintype σ] :
    Grows (fun s => Fintype.card (Mon σ (f s))) :=
  ((hf.add (const 1)).pow (Fintype.card σ)).mono fun _ => Mon.card_le ..
end Grows
private lemma pow_lt_exp (C : ℕ) : ∀ᶠ s : ℕ in atTop, ((s ^ C : ℕ) : ℝ) < Real.exp s := by
  have h := (Real.tendsto_exp_div_pow_atTop C).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with s hs hp
  rw [Function.comp_apply, lt_div_iff₀ (by positivity), one_mul] at hs
  rwa [Nat.cast_pow]
variable [DecidableEq ν]
public abbrev dim (_H : Witness G x y) (J : ℕ) := Fintype.card (Mon (Coord ι ν) J)
private lemma boardModel (S : H.Schedule) (C : ℕ)
    (he : H.e ≤ C)
    (hL : S.L = S.board.s ^ 100000000) (hl : S.L ≤ S.b)
    (hs : 10^1000 ≤ S.stride) (hs' : S.stride ≤ S.b) (hb : S.b ≤ S.s ^ C)
    (hg : Fintype.card (Coord ι ν) * ((S.N+1)*H.dBase) * (S.s^100 + 1) ≤ S.J)
    (hw : (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) ≤ S.b)
    (ht : ∀ l ≤ S.N, ∀ i w j, |(H.mat S.J S.N l i w j : ℝ)| ≤ Real.exp S.b) :
    S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) := by
  have hc : Nat.card S.board.W = (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) := by
    change Nat.card (H.Space S.J S.N) = _
    simp [Space, Track, Nat.card_eq_fintype_card, dim]
    ring
  refine {
    e_pos := H.e_pos
    e_le := he
    d_le := ?_
    d_gap := ?_
    b_low := hL.ge.trans hl
    b_high := hb
    L_eq := hL
    stride_low := hs
    stride_high := hs'
    ib_eq := rfl
    card_M := Nat.card_eq_fintype_card
    card_W := hc
    card_A := ?_
    card_B := ?_
    width := hc.le.trans hw
    T_le := fun i k => ht _ (S.time_le i k) i
  }
  · unfold dim deg
    rw [Mon.card, Mon.card]
    exact Nat.choose_le_choose _ (by omega)
  · unfold dim deg
    rw [Mon.card, Mon.card, add_right_comm S.J]
    exact choose_gap (hg.trans (by omega))
  · change Nat.card (H.ArgA _) = _
    simp [ArgA, Nat.card_eq_fintype_card, dim]
  · intro i
    change Nat.card (H.ArgB _) = _
    simp [ArgB, Nat.card_eq_fintype_card, dim]
private lemma exists_schedule_aux (stride : ℕ) (hp : 0 < stride) (hs : 10^1000 ≤ stride)
    (L : ℕ → ℕ) (hl : Grows L) (hLp : ∀ s, 0 < s → 0 < L s)
    (hL : ∀ s, L s = s ^ 100000000)
    (D : ℕ) (r : ℕ → ℕ) (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s := by
  obtain ⟨A,ha⟩ := H.exists_mat_bound
  let N s := L s * stride + 2*H.e
  let delta s := (N s + 1) * H.dBase
  let J s := Fintype.card (Coord ι ν) * delta s * (s ^ 100 + 1)
  let width s := (2*H.e^2+H.e) * H.dim (H.deg (J s) (N s))
  have hn : Grows N := (hl.mul (.const _)).add (.const _)
  have hd : Grows delta := (hn.add (.const _)).mul (.const _)
  have hj : Grows J :=
    ((Grows.const _).mul hd).mul ((Grows.base.pow _).add (.const _))
  have hw : Grows width :=
    (Grows.const _).mul ((hj.add hd).cardMon (Coord ι ν))
  obtain ⟨a,hbudget⟩ :=
    (hl.max' (.const stride)).max' (((hn.add (.const 1)).mul (.const A)).max'
      (hw.max' (hr J hj)))
  let C := max a (max D H.e)
  refine ⟨C, le_max_of_le_right (le_max_left ..), ?_⟩
  filter_upwards [hbudget, eventually_gt_atTop 0, pow_lt_exp a] with s hbud sp hbin
  simp only [max_le_iff] at hbud
  obtain ⟨⟨hbl,hbs⟩,hbA,hbw,hbr⟩ := hbud
  let S : H.Schedule := {
    s := s
    b := s^a
    L := L s
    stride := stride
    nz_s := ⟨sp.ne'⟩
    nz_b := ⟨(pow_pos sp a).ne'⟩
    nz_L := ⟨(hLp _ sp).ne'⟩
    nz_stride := ⟨hp.ne'⟩
    J := J s
    N := N s
    le := le_rfl
  }
  refine ⟨S,rfl,?_,hbr,hbin⟩
  apply H.boardModel S C (le_max_of_le_right (le_max_right ..)) (hL S.board.s) hbl hs hbs
    (Nat.pow_le_pow_right sp (le_max_left ..)) le_rfl hbw
  intro l hl i w j
  exact (ha _ _ _ hl i w j).trans
    (Real.exp_le_exp.mpr (Nat.cast_le.mpr hbA))
lemma exists_schedule (D : ℕ) (r : ℕ → ℕ)
    (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s :=
  H.exists_schedule_aux (10^1000) (pow_pos (by decide) _) le_rfl
    (fun s => s ^ 100000000) (Grows.base.pow _) (fun _ hs => pow_pos hs _) (fun _ => rfl)
    D r hr
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- Exponential.Lens.Generate
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lens
open Groups Drive Matrix MvPolynomial
variable {m n u : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] {K : IntermediateField ℚ ℂ}
section
variable {I : Type*} {Y : RSys K I u} {A : RSys K I m} {D : RSys K I n} {a : u → ℤ}
omit [DecidableEq m] [DecidableEq n] in
private lemma integral {p : Matrix n m ℂ} (hp : IsRationalPoint ℚ p) :
    ∃ (r : ℤ) (f : Matrix n m ℤ), r ≠ 0 ∧ f.map (Int.castRingHom ℂ) = (r : ℂ) • p := by
  obtain ⟨p, rfl⟩ := isRationalPoint_matrix_iff_range.mp hp
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : n × m => p ij.1 ij.2)
  choose f hf using hr
  refine ⟨r, of (fun i j => f (i, j)), nonZeroDivisors.ne_zero r.property, ?_⟩
  ext i j
  simpa [zsmul_eq_mul] using congrArg (algebraMap ℚ ℂ) (hf (i, j))
section
variable {R S : Type} [CommRing R] [CommRing S]
private def push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) : Pair n (MvPolynomial u R) :=
  P.image (f.map C) (s.map (Int.castRingHom _)) b
omit [DecidableEq m] [DecidableEq n] [Fintype n] [DecidableEq u] [Fintype u] in
private lemma map_push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) (g : R →+* S) (x : u → S) :
    (push P f s b).map (eval₂Hom g x) =
      (P.map (eval₂Hom g x)).image (f.map g) (s.map (Int.castRingHom _)) b := by
  rw [push, Pair.map_image, map_intCast]
  congr 1
  · ext; simp
  · ext; exact map_intCast (eval₂Hom g x) _
end
lemma LensAt.of_surjective (L : LensAt Y A a) {p : Matrix n m ℂ}
    (hp : A.IsHom D p) (hp' : Function.Surjective p.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨j, hj, hj'⟩ := hp.rat.exists_rightInverse hp'
  obtain ⟨r, f, hr, hf⟩ := integral hp.rat
  obtain ⟨t, s, ht, hs⟩ := integral hj
  obtain ⟨q, hq⟩ := isRationalPoint_matrix_iff_range.mp hp.rat_dR
  let f' := (r : K) • q
  refine ⟨⟨push L.B f s (r * t), push L.R f' s (r * t), ?_, ?_, ?_⟩⟩
  · rw [beval, map_push, Int.cast_id, show ⇑(Int.castRingHom ℤ) = id from funext fun _ => Int.cast_id,
      Matrix.map_id, Matrix.map_id]
    apply L.focus.image (mul_ne_zero hr ht)
    apply Matrix.map_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    dsimp only
    rw [Matrix.map_mul, hf, hs, Matrix.smul_mul, Matrix.mul_smul, hj', smul_smul,
      Matrix.map_smul' _ _ _ (_root_.map_mul _), _root_.map_mul, Matrix.map_one]
    all_goals simp
  · obtain ⟨c, hc, h⟩ := L.alongP
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, reval, map_push, map_push]
    refine (h x).image _ _ ?_
    have : f'.map (algebraMap K ℂ) = (r : ℂ) • q.map (algebraMap K ℂ) := by
      ext; simp [f']
    rw [hf, this, hq, RSys.dR, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ _ A.P.val,
      Units.inv_mul, Matrix.mul_one]
  · intro i
    obtain ⟨c, hc, h⟩ := L.alongT i
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, beval, map_push, map_push]
    refine (h x).image _ _ ?_
    rw [hf, Matrix.smul_mul, Matrix.mul_smul, hp.comm]
private lemma hom_dual {p : Matrix n m ℂ} (hp : A.IsHom D p) :
    D.dual.IsHom A.dual pᵀ where
  rat := isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat j i
  rat_dR := by
    have : D.dual.dR A.dual pᵀ = (A.dR D p)ᵀ := by
      rw [RSys.dR, RSys.dR, transpose_mul, transpose_mul, Matrix.mul_assoc]
      rfl
    rw [this]
    exact isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat_dR j i
  comm i := by
    simp only [RSys.dual_T, glDual_val, ← transpose_mul]
    congr 1
    calc
      _ = ((D.T i)⁻¹).val * ((p * (A.T i).val) * ((A.T i)⁻¹).val) := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [hp.comm, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma LensAt.of_injective (L : LensAt Y A a) {j : Matrix m n ℂ}
    (hj : D.IsHom A j) (hj' : Function.Injective j.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨p, _, hp⟩ := hj.rat.exists_leftInverse hj'
  have : Function.Surjective jᵀ.mulVec := mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨pᵀ, by rw [← transpose_mul, hp, transpose_one]⟩
  obtain ⟨M⟩ := L.dual.of_surjective (hom_dual hj) this
  exact ⟨M.dual⟩
lemma LensAt.of_subquotient (L : LensAt Y A a) (h : D.Subquotient A) :
    Nonempty (LensAt Y D a) := by
  obtain ⟨_, _, _, _, hj, hj', hp, hp'⟩ := h
  obtain ⟨L'⟩ := L.of_injective hj hj'
  exact L'.of_surjective hp hp'
end
variable {S : Set Nat.Primes}
private def variablePair (m R : Type) [CommRing R] : Pair m (MvPolynomial (m × m) R) :=
  ⟨of (fun i j => X (j, i)), 1⟩
private lemma variablePair_along {R : Type} [CommRing R] (f : R →+* ℂ) (g : GL m ℂ)
    (x : m × m → ℂ) :
    Along g 1 ((variablePair m ℤ).map (beval x))
      ((variablePair m R).map (eval₂Hom f ((glCopies m g).val *ᵥ x))) := by
  constructor
  · rw [one_smul]
    ext i j
    simp [variablePair, beval, mul_apply, glCopies_mulVec]
    rfl
  · simp [variablePair]
lemma lens_copies (V : Vertex K m) (S : Set Nat.Primes) :
    ∃ a, Nonempty (LensAt ((V.copies m).sys S) (V.sys S) a) := by
  refine ⟨(fun p => (1 : Matrix m m ℤ) p.2 p.1),
    ⟨⟨variablePair m ℤ, variablePair m qbar, ?_, ?_, ?_⟩⟩⟩
  · constructor
    · ext; simp [variablePair, beval]
    · simp [variablePair]
  · exact ⟨1, one_ne_zero, variablePair_along _ V.P⟩
  · intro i
    simp only [Vertex.sys_T, Vertex.copies_galC]
    exact ⟨1, one_ne_zero, variablePair_along _ _⟩
public def Extracted (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ A => ∃ (i : FI) (V : Vertex K i), V.Ready Q ∧ Continuous V.gal ∧
    ∃ a, Nonempty (LensAt (V.sys S) A a)
variable [Closure] {Q : Prop}
lemma extracted_sys {V : Vertex K m} (hv : V.Ready Q) (h : Continuous V.gal) (S : Set Nat.Primes) :
    Extracted K S Q (V.sys S) :=
  ⟨.of (m × m), V.copies m, hv.copies m, Vertex.continuous_gal_copies h, lens_copies V S⟩
lemma extracted_tensorClosed (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    (Extracted K S Q).TensorClosed where
  unit :=
    ⟨.of Empty, Vertex.unit K Empty, Closure.empty _, continuous_const,
      0, ⟨LensAt.unit _ _⟩⟩
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).sum (M.some.inr _ _)⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).tens (M.some.inr _ _)⟩
  dual := by
    rintro _ _ _ _ ⟨i, V, hv, hv', a, L⟩
    exact ⟨_, V, hv, hv', _, ⟨L.some.dual⟩⟩
  subquotient := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ h
    exact ⟨_, V, hv, hv', _, L.some.of_subquotient h⟩
end OAI.NumberTheory.Transcendence.Exponential.Lens
end
end

-- Exponential.Lens.Residual
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lens
open Groups Drive Matrix Arith.Local
variable {m u R S : Type} [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u]
variable [CommRing R] [CommRing S]
public def Sends (B : Pair m (MvPolynomial u ℤ)) (g : GL u R) (h : GL m R) (c : R) : Prop :=
  ∀ x, Along h c (B.map (beval x)) (B.map (beval (g.val *ᵥ x)))
variable {B : Pair m (MvPolynomial u ℤ)} {g g' : GL u R} {h h' : GL m R} {c c' : R}
lemma Sends.mul (a : Sends B g h c) (b : Sends B g' h' c') :
    Sends B (g * g') (h * h') (c * c') := by
  intro x
  rw [Units.val_mul, ← mulVec_mulVec]
  exact (a _).comp (b _)
omit [DecidableEq m] [Fintype m] in
lemma Pair.map_beval_mulVec (B : Pair m (MvPolynomial u ℤ)) (f : R →+* S)
    (g : GL u R) (x : u → R) :
    (B.map (beval (g.val *ᵥ x))).map f =
      B.map (beval ((GeneralLinearGroup.map f g).val *ᵥ (f ∘ x))) := by
  rw [Pair.map_beval]
  exact congrArg (fun y => B.map (beval y)) (funext (f.map_mulVec _ _))
lemma Sends.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c)) :
    Sends B g h c := by
  intro x
  apply Along.of_map f hf
  rw [Pair.map_beval, Pair.map_beval_mulVec]
  exact a _
lemma Sends.map (a : Sends B g h c) (f : R →+* S) (hf : Function.Surjective f) :
    Sends B (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) (f c) := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, f ∘ x = y := ⟨_, funext fun i => (hf (y i)).choose_spec⟩
  have := (a x).map f
  rw [Pair.map_beval, Pair.map_beval_mulVec] at this
  exact this
lemma Sends.read {x : u → R} (a : Sends B g h c) (hx : Focused (B.map (beval x))) :
    (B.map (beval (g.val *ᵥ x))).N = (c * (B.map (beval x)).d) • h.val := by
  rw [(a x).N, hx.N, Matrix.mul_smul, Matrix.mul_one, smul_smul]
lemma Sends.unique [IsDomain R] {x : u → R} (a : Sends B g h c) (b : Sends B g h' c')
    (hc : c ≠ 0) (hx : Focused (B.map (beval x))) : h = h' ∧ c = c' := by
  obtain rfl : c = c' := mul_right_cancel₀ hx.d ((a x).d.symm.trans (b x).d)
  exact ⟨Units.ext (smul_right_injective _ (mul_ne_zero hc hx.d)
    ((a.read hx).symm.trans (b.read hx))), rfl⟩
section
variable {Γ : Type} [Group Γ]
lemma sends_hom [IsDomain R] (g : Γ →* GL u R) (h : Γ → GL m R)
    {x : u → R} (hx : Focused (B.map (beval x)))
    (hh : ∀ σ, ∃ c : Rˣ, Sends B (g σ) (h σ) c) :
    ∃ (ρ : Γ →* GL m R) (χ : Γ →* Rˣ), (∀ σ, ρ σ = h σ) ∧
      ∀ σ, Sends B (g σ) (ρ σ) (χ σ) := by
  choose c hc using hh
  have mul (σ τ) : h (σ * τ) = h σ * h τ ∧
      (c (σ * τ) : R) = (c σ : R) * c τ :=
    (hc _).unique (by rw [_root_.map_mul]; exact (hc _).mul (hc _)) (Units.ne_zero _) hx
  exact ⟨MonoidHom.mk' h (fun _ _ => (mul _ _).1),
    MonoidHom.mk' c (fun _ _ => Units.ext (mul _ _).2), fun _ => rfl, hc⟩
private lemma lift_hom {M N : Type} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) (h : Γ →* Nˣ)
    (hh : ∀ σ, ∃ x, f x = (h σ).val) :
    ∃ ρ : Γ →* Mˣ, ∀ σ, f (ρ σ).val = (h σ).val := by
  choose x hx using hh
  exact ⟨MonoidHom.toHomUnits {
    toFun := x
    map_one' := hf (by simp [hx])
    map_mul' := fun _ _ => hf (by simp [hx]) }, hx⟩
lemma sends_descend [IsDomain S] (f : R →+* S) (hf : Function.Injective f)
    (g : Γ →* GL u R) (h : Γ → GL m S)
    {x : u → R} (hx : Focused (B.map (beval x))) (hu : IsUnit (B.map (beval x)).d)
    (hh : ∀ σ, ∃ c : Sˣ, Sends B (GeneralLinearGroup.map f (g σ)) (h σ) c) :
    ∃ ρ : Γ →* GL m R, (∀ σ, GeneralLinearGroup.map f (ρ σ) = h σ) ∧
      ∀ σ, ∃ c : Rˣ, Sends B (g σ) (ρ σ) c := by
  have hx' := hx.map f (hu.map f).ne_zero
  rw [Pair.map_beval] at hx'
  obtain ⟨r, χ, hr, a⟩ := sends_hom ((GeneralLinearGroup.map f).comp g) h hx' hh
  simp only [MonoidHom.comp_apply] at a
  have liftc (σ) : ∃ t, f t = (χ σ).val := by
    obtain ⟨t, ht⟩ := hu.dvd (a := (B.map (beval ((g σ).val *ᵥ x))).d)
    have eq := (a σ (f ∘ x)).d
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_d, Pair.map_d f, ht,
      _root_.map_mul, mul_comm] at eq
    exact ⟨t, (hu.map f).mul_right_cancel eq⟩
  obtain ⟨c, hc⟩ := lift_hom f.toMonoidHom hf χ liftc
  change ∀ σ, f (c σ).val = _ at hc
  have lifth (σ) : ∃ A : Matrix m m R, A.map f = (r σ).val := by
    let v := c σ * hu.unit
    have eq := (a σ).read hx'
    rw [← Pair.map_beval_mulVec, ← Pair.map_beval, Pair.map_N, Pair.map_d, ← hc,
      ← _root_.map_mul] at eq
    refine ⟨v⁻¹.val • (B.map (beval ((g σ).val *ᵥ x))).N, ?_⟩
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), eq, smul_smul, ← _root_.map_mul]
    change f (v⁻¹.val * v.val) • _ = _
    rw [Units.inv_mul, _root_.map_one, one_smul]
  obtain ⟨ρ, hρ⟩ := lift_hom f.mapMatrix.toMonoidHom (Matrix.map_injective hf) r lifth
  have e (σ) : GeneralLinearGroup.map f (ρ σ) = r σ := Units.ext (hρ σ)
  exact ⟨ρ, fun σ => (e σ).trans (hr σ),
    fun σ => ⟨c σ, .of_map f hf (by rw [e, hc]; exact a σ)⟩⟩
end
namespace LensAt
variable {K : IntermediateField ℚ ℂ} {P : Set Nat.Primes}
variable {V : Vertex K u} {A : RSys qbar (↥P × ↥(GK K)) m} {a : u → ℤ}
variable (L : LensAt (V.sys P) A a)
public def denom : ℤ := (L.B.map (beval a)).d
lemma denom_ne_zero : L.denom ≠ 0 := L.focus.d
lemma focus_cast {R : Type} [CommRing R] (hd : (L.denom : R) ≠ 0) :
    Focused (L.B.map (beval (fun i => (a i : R)))) ∧
    (L.B.map (beval (fun i => (a i : R)))).d = L.denom := by
  change Focused (L.B.map (beval (Int.castRingHom R ∘ a))) ∧
    (L.B.map (beval (Int.castRingHom R ∘ a))).d = _
  rw [← Pair.map_beval]
  exact ⟨L.focus.map _ hd, rfl⟩
lemma sends (p : P) (σ : GK K) :
    ∃ c : ℂˣ, Sends L.B (V.galC p σ) (A.T (p, σ)) c := by
  obtain ⟨c, hc, h⟩ := L.alongT (p, σ)
  exact ⟨Units.mk0 c hc, h⟩
include L in
lemma T_hom (p : P) : ∃ ρ : GK K →* GL m ℂ, ∀ σ, ρ σ = A.T (p, σ) := by
  obtain ⟨ρ, _, h, _⟩ := sends_hom (V.galC p) _
    (L.focus_cast (Int.cast_ne_zero.mpr L.denom_ne_zero)).1 (L.sends p)
  exact ⟨ρ, h⟩
lemma residual (hv : Continuous V.gal) (p : Nat.Primes) (hp : p ∈ P)
    (hd : (L.denom : ZMod p) ≠ 0) :
    ∃ ρ : GK K →* GL m (ZMod p), IsLocallyConstant ρ ∧
      (∀ σ, ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c) ∧
      ∀ (σ) (g : GL m ℤ_[p.val]), GeneralLinearGroup.map (stdEmbInt _) g = A.T (⟨p, hp⟩, σ) →
      ∀ f : MvPolynomial (m × m) ℤ,
        IsUnit (MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) f) →
          MvPolynomial.aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0 := by
  have hu : IsUnit (L.denom : ℤ_[p.val]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]
    exact hd
  obtain ⟨hx, hx'⟩ := L.focus_cast hu.ne_zero
  let g := (GeneralLinearGroup.map (ZHat.proj p)).comp V.gal
  obtain ⟨r, hr, h⟩ := sends_descend (stdEmbInt _) (stdEmbInt_injective _) g
    (fun σ => A.T (⟨p, hp⟩, σ)) hx (hx'.symm ▸ hu) (L.sends ⟨p, hp⟩)
  let ρ := (GeneralLinearGroup.map PadicInt.toZMod).comp r
  have sends (σ) : ∃ c : (ZMod p)ˣ, Sends L.B (V.galMod p σ) (ρ σ) c := by
    obtain ⟨c, hc⟩ := h σ
    have : V.galMod p σ = GeneralLinearGroup.map PadicInt.toZMod (g σ) := by
      ext; exact ZHat.mod_prime p _
    rw [this]
    exact ⟨(c.isUnit.map PadicInt.toZMod).unit, hc.map _ (ZMod.ringHom_surjective _)⟩
  refine ⟨ρ, ?_, sends, ?_⟩
  · have : IsLocallyConstant (V.galMod p) :=
      (IsLocallyConstant.iff_continuous _).mpr (V.continuous_galMod hv p)
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro σ
    filter_upwards [this σ] with τ he
    obtain ⟨c, hc⟩ := sends τ
    obtain ⟨_, hc'⟩ := sends σ
    rw [he] at hc
    exact (hc.unique hc' c.ne_zero (L.focus_cast hd).1).1
  · intro σ x hx f hf
    obtain rfl : x = r σ := Units.ext (Matrix.map_injective (stdEmbInt_injective _)
      (congrArg Units.val (hx.trans (hr σ).symm)))
    have := (hf.map PadicInt.toZMod).ne_zero
    rw [MvPolynomial.map_aeval, show PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p.val]) =
      algebraMap ℤ _ from Subsingleton.elim _ _] at this
    exact this
end LensAt
end OAI.NumberTheory.Transcendence.Exponential.Lens
end
end

-- Groups.Affine.Independence
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {K : Type} [Field K] [Algebra K ℂ] {ι : Type}
theorem ai_iff_zClosureOver {x : ι → ℂ} :
    AlgebraicIndependent K x ↔ zClosureOver K {x} = univ := by
  rw [algebraicIndependent_iff]
  constructor
  · intro h
    refine eq_univ_of_forall fun y =>
      (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mpr fun p hp => ?_
    rw [h p (hp x (mem_singleton _)), map_zero]
  · intro h p hp
    apply MvPolynomial.map_injective _ (algebraMap K ℂ).injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro y
    rw [map_zero, MvPolynomial.eval_map]
    exact (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mp
      (h.ge (mem_univ y)) p (forall_eq.mpr hp)
variable {X Y : Type} [Preaffine X] [Preaffine Y] [HasSigma X] [HasSigma Y]
    [RationalFrame X] [RationalFrame Y] {s : Set X}
theorem Regular.zClosureOver_eq_range {f : s → Y} (hf : Regular f)
    (he : RationalOn K f) {x : s} (hx : zClosureOver K {x.val} = s) :
    zClosureOver K {f x} = zClosure (range f) := by
  have hd : DefinedOver K s := hx ▸ definedOver_zClosureOver
  apply Subset.antisymm
  · exact zClosureOver_minimal (singleton_subset_iff.mpr (subset_zClosure (mem_range_self x)))
      zClosed_zClosure (hd.range he).zClosure
  · refine zClosure_minimal (range_subset_iff.mpr fun y => ?_) zClosed_zClosureOver
    apply hf.mapsTo_zClosureOver_on he hd (mapsTo_singleton.mpr (mem_singleton (f x)))
    rw [image_singleton, hx]
    exact y.prop
theorem Regular.zClosureOver_eq_image {f : X → Y} (hf : Regular f)
    (he : EquivariantOver K f) {x : X} (hx : zClosureOver K {x} = s) :
    zClosureOver K {f x} = zClosure (f '' s) := by
  have hm : x ∈ s := hx ▸ subset_zClosureOver (mem_singleton x)
  rw [← Set.range_domRestrict]
  exact (hf.restrict s).zClosureOver_eq_range (he.restrict s) (x := ⟨x, hm⟩) hx
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.BlockMap
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MatrixApprox
open Function (Injective Surjective Bijective)
variable {ι : Type*} {m n : ι → Type*} {p q R : Type*}
public def blockRows (f : ∀ i, Matrix (m i) p R) : Matrix (Σ i, m i) p R :=
  of fun a => f a.1 a.2
public def blockCols (f : ∀ i, Matrix p (m i) R) : Matrix p (Σ i, m i) R :=
  of fun a b => f b.1 a b.2
@[simp]
lemma blockRows_apply (f : ∀ i, Matrix (m i) p R) (a b) :
    blockRows f a b = f a.1 a.2 b := rfl
@[simp]
lemma blockCols_apply (f : ∀ i, Matrix p (m i) R) (a b) :
    blockCols f a b = f b.1 a b.2 := rfl
section
variable (m R) [Zero R] [One R]
public def blockIn (i : ι) : Matrix (Σ i, m i) (m i) R :=
  basisMap R (Sigma.mk i)
public def blockOut (i : ι) : Matrix (m i) (Σ i, m i) R :=
  (blockIn m R i)ᵀ
lemma blockIn_transpose (i : ι) : (blockIn m R i)ᵀ = blockOut m R i := rfl
lemma blockOut_transpose (i : ι) : (blockOut m R i)ᵀ = blockIn m R i := rfl
end
variable [CommRing R] [Fintype ι] [∀ i, Fintype (m i)]
lemma blockOut_mul (A : Matrix (Σ i, m i) p R) (i : ι) :
    blockOut m R i * A = A.submatrix (Sigma.mk i) id :=
  basisMap_transpose_mul _ A
lemma mul_blockIn (A : Matrix p (Σ i, m i) R) (i : ι) :
    A * blockIn m R i = A.submatrix id (Sigma.mk i) :=
  mul_basisMap A _
section
variable (m R)
@[simp]
lemma blockOut_blockIn (i : ι) [DecidableEq (m i)] :
    blockOut m R i * blockIn m R i = 1 :=
  basisMap_left_inv (by intro _ _ h; injection h)
lemma blockOut_blockIn_ne {i j : ι} (h : i ≠ j) :
    blockOut m R i * blockIn m R j = 0 := by
  classical
  rw [blockOut_mul, blockIn]
  ext a b
  rw [submatrix_apply, basisMap_apply, if_neg (fun he => h (congrArg Sigma.fst he))]
  rfl
lemma minj_blockIn (i : ι) : Injective (blockIn m R i).mulVec := by
  classical
  exact minj_of_mul (A := blockOut m R i) (by rw [blockOut_blockIn]; exact minj_one)
lemma msurj_blockOut (i : ι) : Surjective (blockOut m R i).mulVec := by
  classical
  exact msurj_of_mul (B := blockIn m R i) (by rw [blockOut_blockIn]; exact msurj_one)
end
lemma blockOut_mulVec (v : (Σ i, m i) → R) (i : ι) :
    blockOut m R i *ᵥ v = v ∘ Sigma.mk i :=
  basisMap_transpose_mulVec _ v
lemma blockOut_ext_vec {x y : (Σ i, m i) → R}
    (h : ∀ i, blockOut m R i *ᵥ x = blockOut m R i *ᵥ y) :
    x = y := by
  simp only [blockOut_mulVec] at h
  exact funext fun a => congrFun (h a.1) a.2
@[simp]
lemma blockOut_blockRows (f : ∀ i, Matrix (m i) p R) (i : ι) :
    blockOut m R i * blockRows f = f i :=
  blockOut_mul _ i
@[simp]
lemma blockCols_blockIn (f : ∀ i, Matrix p (m i) R) (i : ι) :
    blockCols f * blockIn m R i = f i :=
  mul_blockIn _ i
lemma blockRows_blockOut_mul (A : Matrix (Σ i, m i) p R) :
    blockRows (fun i => blockOut m R i * A) = A := by
  simp only [blockOut_mul]
  rfl
lemma blockCols_mul_blockIn (A : Matrix p (Σ i, m i) R) :
    blockCols (fun i => A * blockIn m R i) = A := by
  simp only [mul_blockIn]
  rfl
lemma blockOut_ext {A B : Matrix (Σ i, m i) p R}
    (h : ∀ i, blockOut m R i * A = blockOut m R i * B) :
    A = B := by
  rw [← blockRows_blockOut_mul A, funext h, blockRows_blockOut_mul]
lemma blockIn_ext {A B : Matrix p (Σ i, m i) R}
    (h : ∀ i, A * blockIn m R i = B * blockIn m R i) :
    A = B := by
  rw [← blockCols_mul_blockIn A, funext h, blockCols_mul_blockIn]
variable (m R) in
lemma sum_blockIn_blockOut [DecidableEq (Σ i, m i)] :
    ∑ i, blockIn m R i * blockOut m R i = 1 := by
  classical
  apply blockOut_ext
  intro i
  rw [Matrix.mul_sum, Matrix.mul_one, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Matrix.mul_assoc, blockOut_blockIn, Matrix.one_mul]
  · intro j _ h
    rw [← Matrix.mul_assoc, blockOut_blockIn_ne m R h.symm, Matrix.zero_mul]
lemma sum_blockIn_mul (A : Matrix (Σ i, m i) p R) :
    ∑ i, blockIn m R i * (blockOut m R i * A) = A := by
  classical
  simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, sum_blockIn_blockOut, Matrix.one_mul]
lemma sum_mul_blockOut (A : Matrix p (Σ i, m i) R) :
    ∑ i, (A * blockIn m R i) * blockOut m R i = A := by
  classical
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, sum_blockIn_blockOut, Matrix.mul_one]
lemma sum_blockIn_mulVec (v : (Σ i, m i) → R) :
    ∑ i, blockIn m R i *ᵥ blockOut m R i *ᵥ v = v := by
  classical
  simp only [mulVec_mulVec, ← sum_mulVec, sum_blockIn_blockOut, one_mulVec]
lemma sum_mul_block_mul (A : Matrix p (Σ i, m i) R) (B : Matrix (Σ i, m i) q R) :
    ∑ i, (A * blockIn m R i) * (blockOut m R i * B) = A * B := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, sum_blockIn_mul]
lemma blockCols_mul_blockRows (f : ∀ i, Matrix p (m i) R) (g : ∀ i, Matrix (m i) q R) :
    blockCols f * blockRows g = ∑ i, f i * g i := by
  rw [← sum_mul_block_mul]
  simp only [blockCols_blockIn, blockOut_blockRows]
lemma blockRows_eq_sum (f : ∀ i, Matrix (m i) p R) :
    blockRows f = ∑ i, blockIn m R i * f i := by
  rw [← sum_blockIn_mul (blockRows f)]
  simp only [blockOut_blockRows]
lemma blockCols_eq_sum (f : ∀ i, Matrix p (m i) R) :
    blockCols f = ∑ i, f i * blockOut m R i := by
  rw [← sum_mul_blockOut (blockCols f)]
  simp only [blockCols_blockIn]
lemma block_range (A : Matrix p (Σ i, m i) R) :
    A.mulVecLin.range = ⨆ i, (A * blockIn m R i).mulVecLin.range := by
  apply le_antisymm _ (iSup_le fun i => mat_range_mul_le _ _)
  rintro _ ⟨v, rfl⟩
  rw [← sum_blockIn_mulVec v, map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  exact ⟨_, (mulVec_mulVec ..).symm⟩
lemma block_ker [Fintype p] (A : Matrix (Σ i, m i) p R) :
    A.mulVecLin.ker = ⨅ i, (blockOut m R i * A).mulVecLin.ker := by
  apply le_antisymm (le_iInf fun i => mat_le_ker_mul _ _)
  intro v hv
  apply blockOut_ext_vec
  intro i
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_zero]
  exact (Submodule.mem_iInf _).mp hv i
lemma blockCols_range (f : ∀ i, Matrix p (m i) R) :
    (blockCols f).mulVecLin.range = ⨆ i, (f i).mulVecLin.range := by
  rw [block_range]
  simp only [blockCols_blockIn]
lemma blockRows_ker [Fintype p] (f : ∀ i, Matrix (m i) p R) :
    (blockRows f).mulVecLin.ker = ⨅ i, (f i).mulVecLin.ker := by
  rw [block_ker]
  simp only [blockOut_blockRows]
variable [DecidableEq ι] [∀ i, Fintype (n i)]
variable (f : ∀ i, Matrix (n i) (m i) R)
lemma blockDiagonal'_blockIn (i : ι) :
    blockDiagonal' f * blockIn m R i = blockIn n R i * f i := by
  classical
  apply blockOut_ext
  intro j
  rw [← Matrix.mul_assoc (blockOut n R j) (blockIn n R i), mul_blockIn, blockOut_mul]
  by_cases h : j = i
  · subst j
    rw [blockOut_blockIn, Matrix.one_mul]
    exact Matrix.ext (blockDiagonal'_apply_eq f i)
  · rw [blockOut_blockIn_ne n R h, Matrix.zero_mul]
    exact Matrix.ext (fun a b => blockDiagonal'_apply_ne f a b h)
lemma blockOut_blockDiagonal' (i : ι) :
    blockOut n R i * blockDiagonal' f = f i * blockOut m R i := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, blockDiagonal'_transpose,
    blockOut_transpose, blockOut_transpose, blockDiagonal'_blockIn]
lemma blockOut_blockDiagonal'_mulVec (v : (Σ i, m i) → R) (i : ι) :
    blockOut n R i *ᵥ blockDiagonal' f *ᵥ v =
      f i *ᵥ blockOut m R i *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, blockOut_blockDiagonal']
lemma blockDiagonal'_mulVec (v : (Σ i, m i) → R) (i : ι) (a : n i) :
    (blockDiagonal' f *ᵥ v) ⟨i, a⟩ =
      (f i *ᵥ (v ∘ Sigma.mk i)) a := by
  have h := blockOut_blockDiagonal'_mulVec f v i
  rw [blockOut_mulVec, blockOut_mulVec] at h
  exact congrFun h a
variable {f}
lemma minj_blockDiagonal' (h : ∀ i, Injective (f i).mulVec) :
    Injective (blockDiagonal' f).mulVec := by
  intro v w e
  apply blockOut_ext_vec
  intro i
  apply h
  rw [← blockOut_blockDiagonal'_mulVec, ← blockOut_blockDiagonal'_mulVec, e]
lemma msurj_blockDiagonal' (h : ∀ i, Surjective (f i).mulVec) :
    Surjective (blockDiagonal' f).mulVec := by
  intro v
  choose w hw using (fun i => h i (v ∘ Sigma.mk i))
  refine ⟨fun a => w a.1 a.2, ?_⟩
  funext ⟨i, a⟩
  rw [blockDiagonal'_mulVec]
  exact congrFun (hw i) a
lemma mbij_blockDiagonal' (h : ∀ i, Bijective (f i).mulVec) :
    Bijective (blockDiagonal' f).mulVec :=
  ⟨minj_blockDiagonal' (fun i => (h i).1), msurj_blockDiagonal' (fun i => (h i).2)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.Rational
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective)
open MatrixApprox
open Module (finrank)
variable {K : Type} [Field K] [Algebra K ℂ]
public class TwistSMul (X : Type) [HasSigma X] [SMul ℂ X] : Prop where
  twist_smul : ∀ (σ : GalC) (c : ℂ) (x : X), twist σ (c • x) = (twist σ c) • twist σ x
export TwistSMul (twist_smul)
public instance : TwistSMul ℂ where
  twist_smul := twist_mul
public instance {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] [∀ i, SMul ℂ (X i)]
    [∀ i, TwistSMul (X i)] : TwistSMul (∀ i, X i) where
  twist_smul σ c x := funext fun i => twist_smul σ c (x i)
public instance {m n X : Type} [HasSigma X] [SMul ℂ X] [TwistSMul X] :
    TwistSMul (Matrix m n X) :=
  inferInstanceAs (TwistSMul (m → n → X))
lemma IsRationalPoint.csmul {X : Type} [HasSigma X] [SMul ℂ X] [TwistSMul X]
    {c : ℂ} {x : X} (hc : IsRationalPoint K c) (hx : IsRationalPoint K x) :
    IsRationalPoint K (c • x) := by
  intro σ h
  rw [twist_smul, hc σ h, hx σ h]
section
variable {X : Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X] [TwistAdd X] [TwistSMul X]
local instance _linst_of_ringEquiv.{_su0, _su1} {R₁ : Type _su0} {R₂ : Type _su1} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (e : R₁ →+* R₂) (e.symm : R₂ →+* R₁) := RingHomInvPair.of_ringEquiv e
local instance _linst_of_ringEquiv_symm.{_su0, _su1} {R₁ : Type _su0} {R₂ : Type _su1} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) : RingHomInvPair (e.symm : R₂ →+* R₁) (e : R₁ →+* R₂) := RingHomInvPair.of_ringEquiv_symm e
public def twistSemiLinear (σ : GalC) : X ≃ₛₗ[(σ : ℂ →+* ℂ)] X where
  __ := twistAddEquiv σ
  map_smul' := twist_smul σ
lemma twistSemiLinear_apply (σ : GalC) (x : X) :
    twistSemiLinear σ x = twist σ x := rfl
public def twistSub (σ : GalC) : Submodule ℂ X ≃o Submodule ℂ X :=
  Submodule.orderIsoMapComap (twistSemiLinear σ)
variable (σ : GalC) (S : Submodule ℂ X)
lemma coe_twistSub : (twistSub σ S : Set X) = twist σ '' SetLike.coe S := rfl
lemma mem_twistSub {x : X} :
    x ∈ twistSub σ S ↔ twist σ.symm x ∈ S :=
  Submodule.mem_map_equiv (e := twistSemiLinear σ) S
lemma twist_mem_twistSub {x : X} :
    twist σ x ∈ twistSub σ S ↔ x ∈ S := by rw [mem_twistSub, twist_symm_twist]
lemma symm_twistSub : (twistSub (X := X) σ).symm = twistSub σ.symm :=
  OrderIso.ext (funext fun S => Submodule.ext fun _ => (mem_twistSub σ.symm S).symm)
lemma twistSub_trans (σ τ : GalC) (S : Submodule ℂ X) :
    twistSub (σ.trans τ) S = twistSub τ (twistSub σ S) := by
  apply SetLike.coe_injective
  rw [coe_twistSub, coe_twistSub, coe_twistSub, Set.image_image,
    funext (twist_trans σ τ : ∀ x : X, _)]
lemma twistSub_span (s : Set X) :
    twistSub σ (Submodule.span ℂ s) = Submodule.span ℂ (twist σ '' s) :=
  Submodule.map_span (twistSemiLinear σ).toLinearMap _
variable {σ S}
lemma DefinedOver.twistSub_eq (h : DefinedOver K (SetLike.coe S)) (hσ : Fixes σ K) :
    twistSub σ S = S :=
  SetLike.coe_injective ((coe_twistSub σ S).trans (h.image_twist hσ))
lemma definedOver_iff_twistSub :
    DefinedOver K (SetLike.coe S) ↔ ∀ σ, Fixes σ K → twistSub σ S = S := by
  refine ⟨fun h _ hσ => h.twistSub_eq hσ, fun h σ hσ x hx => ?_⟩
  change twist σ x ∈ S
  rw [← h σ hσ, twist_mem_twistSub]
  exact hx
lemma DefinedOver.sub_span {s : Set X} (hs : DefinedOver K s) :
    DefinedOver K (SetLike.coe (Submodule.span ℂ s)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_span, hs.image_twist hσ]
lemma IsRationalPoint.definedOver_span {x : X} (hx : IsRationalPoint K x) :
    DefinedOver K (SetLike.coe (ℂ ∙ x)) :=
  (definedOver_singleton_iff.mpr hx).sub_span
lemma definedOver_sub_top :
    DefinedOver K (SetLike.coe (⊤ : Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_top _
lemma definedOver_sub_bot :
    DefinedOver K (SetLike.coe (⊥ : Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_bot _
lemma DefinedOver.sub_sup {T : Submodule ℂ X}
    (h : DefinedOver K (SetLike.coe S)) (h' : DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊔ T)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_sup, h.twistSub_eq hσ, h'.twistSub_eq hσ]
lemma DefinedOver.sub_iSup {ι : Sort*} {U : ι → Submodule ℂ X}
    (h : ∀ i, DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨆ i, U i)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iSup]
  exact iSup_congr fun i => (h i).twistSub_eq hσ
lemma DefinedOver.sub_inf {T : Submodule ℂ X}
    (h : DefinedOver K (SetLike.coe S)) (h' : DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊓ T)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_inf, h.twistSub_eq hσ, h'.twistSub_eq hσ]
lemma DefinedOver.sub_iInf {ι : Sort*} {U : ι → Submodule ℂ X}
    (h : ∀ i, DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨅ i, U i)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iInf]
  exact iInf_congr fun i => (h i).twistSub_eq hσ
end
variable {l m n p : Type}
lemma twist_basisMap (σ : GalC) (f : n → m) :
    twist σ (basisMap ℂ f) = basisMap ℂ f :=
  basisMap_map ℂ f σ
lemma isRationalPoint_basisMap (f : n → m) :
    IsRationalPoint K (basisMap ℂ f) :=
  fun σ _ => twist_basisMap σ f
lemma twist_kronecker (σ : GalC) (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    twist σ (A ⊗ₖ B) = twist σ A ⊗ₖ twist σ B := by
  ext
  exact map_mul σ _ _
lemma twist_vecTensor (σ : GalC) (v : n → ℂ) (w : m → ℂ) :
    twist σ (vecTensor v w) = vecTensor (twist σ v) (twist σ w) :=
  funext fun _ => map_mul σ _ _
lemma twist_fromRows (σ : GalC) (A : Matrix m n ℂ) (B : Matrix l n ℂ) :
    twist σ (fromRows A B) = fromRows (twist σ A) (twist σ B) :=
  fromRows_map A B σ
lemma twist_fromCols (σ : GalC) (A : Matrix m n ℂ) (B : Matrix m p ℂ) :
    twist σ (fromCols A B) = fromCols (twist σ A) (twist σ B) :=
  fromCols_map A B σ
lemma twist_submatrix (σ : GalC) (A : Matrix m n ℂ) (f : l → m) (g : p → n) :
    twist σ (A.submatrix f g) = (twist σ A).submatrix f g := rfl
namespace IsRationalPoint
variable {A : Matrix m n ℂ}
lemma mat_mul [Fintype n] {B : Matrix n p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A * B) := by
  intro σ hσ
  rw [twist_matrix_mul, h σ hσ, h' σ hσ]
lemma mulVec [Fintype n] {B : n → ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A *ᵥ B) := by
  intro σ hσ
  rw [twist_matrix_mulVec, h σ hσ, h' σ hσ]
lemma kronecker {B : Matrix l p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (A ⊗ₖ B) := by
  intro σ hσ
  rw [twist_kronecker, h σ hσ, h' σ hσ]
lemma fromRows {B : Matrix l n ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (fromRows A B) := by
  intro σ hσ
  rw [twist_fromRows, h σ hσ, h' σ hσ]
lemma fromCols {B : Matrix m p ℂ} (h : IsRationalPoint K A)
    (h' : IsRationalPoint K B) : IsRationalPoint K (fromCols A B) := by
  intro σ hσ
  rw [twist_fromCols, h σ hσ, h' σ hσ]
lemma fromBlocks {B : Matrix m p ℂ} {C : Matrix l n ℂ} {D : Matrix l p ℂ}
    (hA : IsRationalPoint K A) (hB : IsRationalPoint K B)
    (hC : IsRationalPoint K C) (hD : IsRationalPoint K D) :
    IsRationalPoint K (fromBlocks A B C D) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (hA.fromCols hB).fromRows (hC.fromCols hD)
lemma transpose (h : IsRationalPoint K A) : IsRationalPoint K Aᵀ := by
  intro σ hσ
  rw [twist_matrix_transpose, h σ hσ]
lemma submatrix (h : IsRationalPoint K A) (f : l → m) (g : p → n) :
    IsRationalPoint K (A.submatrix f g) := by
  intro σ hσ
  rw [twist_submatrix, h σ hσ]
lemma col (h : IsRationalPoint K A) (j : n) : IsRationalPoint K (A.col j) :=
  isRationalPoint_pi_iff.mpr fun i => isRationalPoint_matrix_iff.mp h i j
lemma vecTensor {v : n → ℂ} {w : m → ℂ}
    (h : IsRationalPoint K v) (h' : IsRationalPoint K w) :
    IsRationalPoint K (vecTensor v w) := by
  intro σ hσ
  rw [twist_vecTensor, h σ hσ, h' σ hσ]
lemma gl_val [Fintype n] [DecidableEq n] {g : GL n ℂ} (h : IsRationalPoint K g) :
    IsRationalPoint K g.val :=
  isRationalPoint_gl_iff.mp h
lemma mat_cancel_left [Fintype n] {B : Matrix n p ℂ}
    (hA : IsRationalPoint K A) (hi : Injective A.mulVec)
    (h : IsRationalPoint K (A * B)) : IsRationalPoint K B := by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul, hA σ hσ] at h
  exact Groups.mat_cancel_left hi h
lemma mat_cancel_right [Fintype n] [Fintype m] {B : Matrix l m ℂ}
    (hA : IsRationalPoint K A) (hs : Surjective A.mulVec)
    (h : IsRationalPoint K (B * A)) : IsRationalPoint K B := by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul, hA σ hσ] at h
  exact Groups.mat_cancel_right hs h
end IsRationalPoint
variable [Fintype n]
lemma twistSub_map (σ : GalC) (A : Matrix m n ℂ) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (S.map A.mulVecLin) =
      (twistSub σ S).map (twist σ A).mulVecLin := by
  apply SetLike.coe_injective
  rw [coe_twistSub, Submodule.map_coe, Submodule.map_coe, coe_twistSub,
    Set.image_image, Set.image_image]
  exact congrArg (· '' (SetLike.coe S)) (funext (twist_matrix_mulVec σ A))
lemma twistSub_comap (σ : GalC) (A : Matrix m n ℂ) (S : Submodule ℂ (m → ℂ)) :
    twistSub σ (S.comap A.mulVecLin) =
      (twistSub σ S).comap (twist σ A).mulVecLin := by
  ext
  rw [mem_twistSub, Submodule.mem_comap, Submodule.mem_comap, mem_twistSub,
    mulVecLin_apply, mulVecLin_apply, twist_matrix_mulVec, twist_symm_twist]
lemma twistSub_range (σ : GalC) (A : Matrix m n ℂ) :
    twistSub σ A.mulVecLin.range = (twist σ A).mulVecLin.range := by
  rw [← Submodule.map_top, twistSub_map, map_top, Submodule.map_top]
lemma twistSub_ker (σ : GalC) (A : Matrix m n ℂ) :
    twistSub σ A.mulVecLin.ker = (twist σ A).mulVecLin.ker := by
  rw [← Submodule.comap_bot, twistSub_comap, map_bot, Submodule.comap_bot]
lemma twistSub_glSub [DecidableEq n] (σ : GalC) (g : GL n ℂ) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (glSub g S) = glSub (twist σ g) (twistSub σ S) :=
  twistSub_map ..
lemma twistSub_dotPerp (σ : GalC) (S : Submodule ℂ (n → ℂ)) :
    twistSub σ (dotPerp S) = dotPerp (twistSub σ S) := by
  obtain ⟨A, _, h⟩ := exists_minj_range S (Fintype.card_fin _).symm
  rw [← h, twistSub_range, dotPerp_range, dotPerp_range, twistSub_ker,
    twist_matrix_transpose]
variable {S : Submodule ℂ (n → ℂ)} {T : Submodule ℂ (m → ℂ)} {A : Matrix m n ℂ}
lemma matStable_twist_iff {B : Matrix n n ℂ} (σ : GalC) :
    MatStable (twist σ B) (twistSub σ S) ↔ MatStable B S := by
  rw [matStable_iff_map_le, matStable_iff_map_le, ← twistSub_map, OrderIso.le_iff_le]
lemma MatStable.twist {B : Matrix n n ℂ} (h : MatStable B S) (σ : GalC) :
    MatStable (twist σ B) (twistSub σ S) :=
  (matStable_twist_iff σ).mpr h
lemma DefinedOver.mat_map (h : DefinedOver K (SetLike.coe S)) (hA : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (S.map A.mulVecLin)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_map, h.twistSub_eq hσ, hA σ hσ]
lemma DefinedOver.mat_comap (h : DefinedOver K (SetLike.coe T)) (hA : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (T.comap A.mulVecLin)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_comap, h.twistSub_eq hσ, hA σ hσ]
lemma IsRationalPoint.definedOver_range (h : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.range) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_range, h σ hσ]
lemma IsRationalPoint.definedOver_ker (h : IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.ker) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_ker, h σ hσ]
lemma DefinedOver.dotPerp (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (dotPerp S)) := by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_dotPerp, h.twistSub_eq hσ]
variable [Fintype m]
lemma DefinedOver.exists_mat_pivot [DecidableEq m]
    (h : DefinedOver K (SetLike.coe S)) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (A : Matrix n m ℂ) (f : m ↪ n), IsRationalPoint K A ∧
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1 := by
  obtain ⟨A, f, hi, rfl, he⟩ := Groups.exists_mat_pivot S hd
  refine ⟨A, f, ?_, hi, rfl, he⟩
  intro σ hσ
  apply mat_pivot_unique _ he
  · rw [← twistSub_range, h.twistSub_eq hσ]
  · rw [← twist_submatrix, he, twist_one]
lemma DefinedOver.exists_minj_range
    (h : DefinedOver K (SetLike.coe S)) (hd : finrank ℂ S = Fintype.card m) :
    ∃ A : Matrix n m ℂ, IsRationalPoint K A ∧ Injective A.mulVec ∧ A.mulVecLin.range = S := by
  classical
  obtain ⟨A, _, hr, hi, he, _⟩ := h.exists_mat_pivot hd
  exact ⟨A, hr, hi, he⟩
lemma DefinedOver.exists_msurj_ker (h : DefinedOver K (SetLike.coe S))
    (hd : finrank ℂ (Groups.dotPerp S) = Fintype.card m) :
    ∃ A : Matrix m n ℂ, IsRationalPoint K A ∧ Surjective A.mulVec ∧ A.mulVecLin.ker = S := by
  obtain ⟨A, hr, hi, he⟩ := h.dotPerp.exists_minj_range hd
  refine ⟨Aᵀ, hr.transpose, msurj_transpose.mpr hi, ?_⟩
  rw [← dotPerp_range, he, dotPerp_dotPerp]
lemma DefinedOver.span_rat (h : DefinedOver K (SetLike.coe S)) :
    Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S := by
  obtain ⟨A, hr, _, he⟩ := h.exists_minj_range (Fintype.card_fin _).symm
  rw [← he]
  exact le_antisymm (Submodule.span_le.mpr fun _ hv => hv.1)
    ((mat_range_le A).mpr fun j => Submodule.subset_span ⟨mat_col_mem_range A j, hr.col j⟩)
lemma definedOver_iff_span_rat :
    DefinedOver K (SetLike.coe S) ↔
      Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S := by
  refine ⟨DefinedOver.span_rat, fun h => ?_⟩
  rw [← h]
  exact (DefinedOver.of_isRationalPoint (fun _ hv => hv.2)).sub_span
lemma DefinedOver.le_of_rat (h : DefinedOver K (SetLike.coe S))
    {U : Submodule ℂ (n → ℂ)}
    (h' : ∀ v ∈ S, IsRationalPoint K v → v ∈ U) :
    S ≤ U := by
  rw [← h.span_rat, Submodule.span_le]
  exact fun _ hv => h' _ hv.1 hv.2
lemma DefinedOver.span_rat_of_range
    {X : Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X]
    {U : Submodule ℂ X} (h : DefinedOver K (SetLike.coe U))
    (f : (n → ℂ) →ₗ[ℂ] X) (hf : EquivariantOver K f) (hu : U ≤ f.range) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_
  have hc : DefinedOver K (SetLike.coe (U.comap f)) := h.preimage hf
  apply (Submodule.map_comap_eq_self hu).ge.trans
  rw [Submodule.map_le_iff_le_comap]
  exact hc.le_of_rat fun _ hv hr => Submodule.subset_span ⟨hv, hr.map hf⟩
lemma DefinedOver.span_rat_matrix {U : Submodule ℂ (Matrix m n ℂ)}
    (h : DefinedOver K (SetLike.coe U)) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U := by
  let f : (m × n → ℂ) →ₗ[ℂ] Matrix m n ℂ :=
    { toFun := fun v => of fun i j => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact h.span_rat_of_range f (fun _ _ _ => rfl)
    (fun M _ => ⟨fun ij => M ij.1 ij.2, rfl⟩)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Groups.RSys.Reindex
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section gl
variable {R n m k n' m' : Type*} [CommRing R]
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
variable (x : GL n R) (y : GL m R) (z : GL k R)
variable (e : n ≃ n') (f : m ≃ m')
@[simp] lemma glReindex_refl : glReindex (Equiv.refl _) x = x := rfl
lemma glReindex_trans (g : n' ≃ k) :
    glReindex (e.trans g) x = glReindex g (glReindex e x) := rfl
@[simp] lemma glReindex_symm_apply (e : n ≃ n') :
    glReindex e.symm (glReindex e x) = x :=
  (glReindex e).symm_apply_apply _
@[simp] lemma glReindex_apply_symm (e : n' ≃ n) :
    glReindex e (glReindex e.symm x) = x :=
  (glReindex e).apply_symm_apply _
lemma glReindex_sumCongr :
    glReindex (Equiv.sumCongr e f) (glSum (x, y)) =
      glSum (glReindex e x, glReindex f y) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumComm :
    glReindex (Equiv.sumComm n m) (glSum (x, y)) = glSum (y, x) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumAssoc :
    glReindex (Equiv.sumAssoc n m k) (glSum (glSum (x, y), z)) =
      glSum (x, glSum (y, z)) := by
  ext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl
lemma glReindex_sumEmpty [IsEmpty m] :
    glReindex (Equiv.sumEmpty n m) (glSum (x, y)) = x := rfl
lemma glReindex_emptySum [IsEmpty n] :
    glReindex (Equiv.emptySum n m) (glSum (x, y)) = y := rfl
lemma glReindex_prodCongr :
    glReindex (Equiv.prodCongr e f) (glTens (x, y)) =
      glTens (glReindex e x, glReindex f y) := rfl
lemma glReindex_prodComm :
    glReindex (Equiv.prodComm n m) (glTens (x, y)) = glTens (y, x) := by
  ext ⟨i', i⟩ ⟨j', j⟩
  exact _root_.mul_comm (x.val i j) (y.val i' j')
lemma glReindex_prodAssoc :
    glReindex (Equiv.prodAssoc n m k) (glTens (glTens (x, y), z)) =
      glTens (x, glTens (y, z)) := by
  ext ⟨i, i', i''⟩ ⟨j, j', j''⟩
  exact _root_.mul_assoc (x.val i j) (y.val i' j') (z.val i'' j'')
lemma glReindex_prodPUnit :
    glReindex (Equiv.prodPUnit n) (glTens (x, (1 : GL PUnit R))) = x := by
  ext i j
  simp
lemma glReindex_punitProd :
    glReindex (Equiv.punitProd n) (glTens ((1 : GL PUnit R), x)) = x := by
  ext i j
  simp
lemma glReindex_sumProdDistrib :
    glReindex (Equiv.sumProdDistrib n m k) (glTens (glSum (x, y), z)) =
      glSum (glTens (x, z), glTens (y, z)) := by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_prodSumDistrib :
    glReindex (Equiv.prodSumDistrib n m k) (glTens (x, glSum (y, z))) =
      glSum (glTens (x, y), glTens (x, z)) := by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_glDual : glReindex e (glDual x) = glDual (glReindex e x) := rfl
lemma glDual_glSum : glDual (glSum (x, y)) = glSum (glDual x, glDual y) := by
  ext i j
  cases i <;> cases j <;> rfl
lemma glDual_glTens : glDual (glTens (x, y)) = glTens (glDual x, glDual y) := rfl
end gl
variable {n m k n' m' : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
namespace TensorExpr
public def idxCongr (e : n ≃ n') (u : TensorExpr) : u.idx n ≃ u.idx n' :=
  TensorExpr.rec (motive := fun v => v.idx n ≃ v.idx n')
    e (.refl Unit) (fun _ _ i j => .sumCongr i j) (fun _ _ i j => .prodCongr i j)
      (fun _ i => i) u
lemma glReindex_eval {R : Type*} [CommRing R] (x : GL n R) (e : n ≃ n') (u : TensorExpr) :
    glReindex (u.idxCongr e) (u.eval x) = u.eval (glReindex e x) := by
  induction u with
  | x => rfl
  | one => rfl
  | plus u v ih jh =>
    rw [eval_plus, eval_plus, ← ih, ← jh]
    exact glReindex_sumCongr ..
  | tens u v ih jh =>
    rw [eval_tens, eval_tens, ← ih, ← jh]
    exact glReindex_prodCongr ..
  | dual u ih => rw [eval_dual, eval_dual, ← ih]; rfl
end TensorExpr
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I k)
variable (e : n ≃ n') (f : m ≃ m')
@[simp] lemma reindex_refl : X.reindex (.refl _) = X := rfl
lemma reindex_trans (g : n' ≃ k) : X.reindex (e.trans g) = (X.reindex e).reindex g := rfl
@[simp] lemma reindex_reindex_symm : (X.reindex e).reindex e.symm = X := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]
@[simp] lemma reindex_symm_reindex (e : n' ≃ n) :
    (X.reindex e.symm).reindex e = X :=
  X.reindex_reindex_symm e.symm
lemma reindex_eq_iff_eq_reindex_symm (e : n ≃ m) :
    X.reindex e = Y ↔ X = Y.reindex e.symm :=
  ⟨fun h => by rw [← h, reindex_reindex_symm], fun h => by rw [h, reindex_symm_reindex]⟩
lemma reindex_sumCongr :
    (X.sum Y).reindex (Equiv.sumCongr e f) = (X.reindex e).sum (Y.reindex f) :=
  RSys.ext (glReindex_sumCongr ..) (funext fun _ => glReindex_sumCongr ..)
lemma reindex_sumComm :
    (X.sum Y).reindex (Equiv.sumComm n m) = Y.sum X :=
  RSys.ext (glReindex_sumComm ..) (funext fun _ => glReindex_sumComm ..)
lemma reindex_sumAssoc :
    ((X.sum Y).sum Z).reindex (Equiv.sumAssoc n m k) = X.sum (Y.sum Z) :=
  RSys.ext (glReindex_sumAssoc ..) (funext fun _ => glReindex_sumAssoc ..)
lemma reindex_sumEmpty [IsEmpty m] :
    (X.sum Y).reindex (Equiv.sumEmpty n m) = X :=
  RSys.ext (glReindex_sumEmpty ..) (funext fun _ => glReindex_sumEmpty ..)
lemma reindex_emptySum [IsEmpty n] :
    (X.sum Y).reindex (Equiv.emptySum n m) = Y :=
  RSys.ext (glReindex_emptySum ..) (funext fun _ => glReindex_emptySum ..)
lemma reindex_prodCongr :
    (X.tens Y).reindex (Equiv.prodCongr e f) = (X.reindex e).tens (Y.reindex f) :=
  RSys.ext (glReindex_prodCongr ..) (funext fun _ => glReindex_prodCongr ..)
lemma reindex_prodComm :
    (X.tens Y).reindex (Equiv.prodComm n m) = Y.tens X :=
  RSys.ext (glReindex_prodComm ..) (funext fun _ => glReindex_prodComm ..)
lemma reindex_prodAssoc :
    ((X.tens Y).tens Z).reindex (Equiv.prodAssoc n m k) = X.tens (Y.tens Z) :=
  RSys.ext (glReindex_prodAssoc ..) (funext fun _ => glReindex_prodAssoc ..)
lemma reindex_prodPUnit :
    (X.tens (unit K I)).reindex (Equiv.prodPUnit n) = X :=
  RSys.ext (glReindex_prodPUnit ..) (funext fun _ => glReindex_prodPUnit ..)
lemma reindex_punitProd :
    ((unit K I).tens X).reindex (Equiv.punitProd n) = X :=
  RSys.ext (glReindex_punitProd ..) (funext fun _ => glReindex_punitProd ..)
lemma reindex_sumProdDistrib :
    ((X.sum Y).tens Z).reindex (Equiv.sumProdDistrib n m k) = (X.tens Z).sum (Y.tens Z) :=
  RSys.ext (glReindex_sumProdDistrib ..) (funext fun _ => glReindex_sumProdDistrib ..)
lemma reindex_prodSumDistrib :
    (X.tens (Y.sum Z)).reindex (Equiv.prodSumDistrib n m k) = (X.tens Y).sum (X.tens Z) :=
  RSys.ext (glReindex_prodSumDistrib ..) (funext fun _ => glReindex_prodSumDistrib ..)
lemma reindex_dual :
    X.dual.reindex e = (X.reindex e).dual := rfl
lemma reindex_eval (u : TensorExpr) :
    (X.eval u).reindex (u.idxCongr e) = (X.reindex e).eval u :=
  RSys.ext (u.glReindex_eval ..) (funext fun _ => u.glReindex_eval ..)
lemma reindex_changeFrames (b d) :
    (X.changeFrames b d).reindex e =
      (X.reindex e).changeFrames (glReindex e b) (glReindex e d) := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma reindex_trivialSys :
    (trivialSys K I n).reindex e = trivialSys K I n' := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma dual_dual : X.dual.dual = X := rfl
@[simp] lemma dual_unit : (unit K I).dual = unit K I := by
  simp [RSys.ext_iff, funext_iff]
lemma dual_sum : (X.sum Y).dual = X.dual.sum Y.dual :=
  RSys.ext (glDual_glSum ..) (funext fun _ => glDual_glSum ..)
lemma dual_tens : (X.tens Y).dual = X.dual.tens Y.dual := rfl
@[simp] lemma dual_trivialSys :
    (trivialSys K I n).dual = trivialSys K I n := by
  simp [RSys.ext_iff, funext_iff]
lemma dual_eval (u : TensorExpr) :
    (X.eval u).dual = X.dual.eval u := by
  induction u with
  | x => rfl
  | one => exact dual_unit
  | plus _ _ ih jh => rw [eval_plus, dual_sum, ih, jh, eval_plus]
  | tens _ _ ih jh => rw [eval_tens, dual_tens, ih, jh, eval_tens]
  | dual _ ih => rw [eval_dual, ih, eval_dual]
open MatrixApprox
lemma dR_reindex :
    X.dR (X.reindex e) (basisMap ℂ e) = basisMap ℂ e := by
  rw [dR, reindex_P, gl_mul_inv_eq, msq_glReindex]
lemma isHom_reindex : X.IsHom (X.reindex e) (basisMap ℂ e) where
  rat := fun σ _ => basisMap_map ℂ e σ
  rat_dR := by
    rw [dR_reindex]
    exact fun σ _ => basisMap_map ℂ e σ
  comm _ := msq_glReindex ..
lemma reindex_dR (g : Matrix m n ℂ) :
    (X.reindex e).dR (Y.reindex f) (Matrix.reindex f e g) =
      Matrix.reindex f e (X.dR Y g) := by
  simp [dR]
variable {X Y} in
lemma IsHom.reindex {g : Matrix m n ℂ} (h : X.IsHom Y g) :
    (X.reindex e).IsHom (Y.reindex f) (Matrix.reindex f e g) where
  rat σ hσ := congrArg (Matrix.reindex f e) (h.rat σ hσ)
  rat_dR := by
    rw [reindex_dR]
    exact fun σ hσ => congrArg (Matrix.reindex f e) (h.rat_dR σ hσ)
  comm i := by simp [h.comm]
lemma reindex_subquotient : (X.reindex e).Subquotient X :=
  ⟨.of n, X, _, _, X.isHom_reindex (.refl n), (mbij_basisMap _).1,
    X.isHom_reindex e, (mbij_basisMap _).2⟩
lemma subquotient_reindex : X.Subquotient (X.reindex e) := by
  simpa using (X.reindex e).reindex_subquotient e.symm
variable {p : Pred K I}
lemma Pred.TensorClosed.reindex (h : p.TensorClosed) {X : RSys K I n} (hx : p X)
    (e : n ≃ n') : p (X.reindex e) :=
  h.subquotient hx (X.reindex_subquotient e)
lemma Pred.TensorClosed.reindex_iff (h : p.TensorClosed) :
    p (X.reindex e) ↔ p X :=
  ⟨fun hx => h.subquotient hx (X.subquotient_reindex e), fun hx => h.reindex hx e⟩
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- Groups.Hodge.Tate
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
public def hTate : HSys Unit where
  P := gl1.symm tatePeriodUnit
  T t := gl1.symm (t.1 * t.2)⁻¹
@[simp]
lemma gl1_hTate_P : gl1 hTate.P = tatePeriodUnit := gl1.apply_symm_apply _
lemma hTate_P_apply : hTate.P () () = tatePeriod := rfl
@[simp]
lemma gl1_hTate_T (t : HT) : gl1 (hTate.T t) = (t.1 * t.2)⁻¹ := gl1.apply_symm_apply _
lemma hTate_tateAction : hTate.TateAction id := gl1_hTate_T
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- Exponential.Displacement.Sampling
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Arith
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable (i : Fin H.e)
public def success (z z' : Coord ι ν → R) : R :=
  (aeval z H.goodPoly * aeval z' H.goodPoly) *
    (aeval z (H.u i) * aeval z' H.d - aeval z' (H.u i) * aeval z H.d)
private lemma mapAE {τ : Type*} (f : R →+* S) (z : τ → R) (p : MvPolynomial τ ℤ) :
    f (aeval z p) = aeval (f ∘ z) p :=
  AlgHom.congr_fun (comp_aeval z f.toIntAlgHom) p
private lemma degreeMap {τ : Type*} (f : R →+* S) (p : MvPolynomial τ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)
lemma map_success (f : R →+* S) (z z' : Coord ι ν → R) :
    f (H.success i z z') = H.success i (f ∘ z) (f ∘ z') := by
  simp only [success, map_mul, map_sub, mapAE]
variable {k : Type} [Field k]
lemma good_of_success {z z' : Coord ι ν → k} (h : H.success i z z' ≠ 0) :
    H.Good z ∧ H.Good z' ∧
      aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d := by
  unfold success at h
  obtain ⟨hg,hn⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hne,hne'⟩ := mul_ne_zero_iff.mp hg
  have hz := H.good_of_aeval_ne hne
  have hz' := H.good_of_aeval_ne hne'
  exact ⟨hz,hz',mt (div_eq_div_iff hz.d_ne hz'.d_ne).mp (sub_ne_zero.mp hn)⟩
public def pointPoly (g : Matrix ι ι R) : MvPolynomial (Coord ι ν) R :=
  H.success i X (translate X (g.map C))
omit [DecidableEq ι] [Fintype ν] in
private lemma evalShift (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z ∘ translate X (g.map C) = translate z g := by
  rw [map_translate]
  congr 1
  · ext; simp
  · ext; simp
lemma eval_pointPoly (z : Coord ι ν → R) (g : Matrix ι ι R) :
    eval z (H.pointPoly i g) = H.success i z (translate z g) := by
  rw [pointPoly, map_success, evalShift, show eval z ∘ X = z by ext; simp]
lemma exists_pointPoly_ne :
    ∃ i, ∃ g ∈ G, H.pointPoly i g.val ≠ 0 := by
  obtain ⟨i,g,hg,hm⟩ := H.moves
  have hx : aeval x H.goodPoly ≠ 0 :=
    (map_ne_zero_iff _ (H.indep.restrictScalars Int.cast_injective)).mpr H.goodPoly_ne
  refine ⟨i,g,hg,?_⟩
  unfold pointPoly success
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · apply ne_zero_of_map (f := eval x)
    rw [mapAE, show eval x ∘ X = x by ext; simp]
    exact hx
  · apply ne_zero_of_map (f := eval (translate x g⁻¹.val))
    rw [mapAE, evalShift, ← translate_mul, Units.inv_mul, translate_one]
    exact hx
  · apply ne_zero_of_map (f := eval x)
    simp only [map_sub, map_mul, mapAE, evalShift, show eval x ∘ X = x by ext; simp]
    exact sub_ne_zero.mpr hm
private def unknownMat : Matrix ι ι (MvPolynomial (ι × ι) R) :=
  .of fun i j => X (i,j)
private lemma specPointPoly (g : Matrix ι ι R) :
    MvPolynomial.map (aeval (R:=ℤ) (fun ij => g ij.1 ij.2)).toRingHom
        (H.pointPoly i unknownMat) =
      H.pointPoly i g := by
  unfold pointPoly
  rw [map_success, map_translate, show MvPolynomial.map _ ∘ X = X from
    funext (fun _ => MvPolynomial.map_X _ _)]
  congr 2
  ext i j : 2
  simp [unknownMat]
lemma exists_test :
    ∃ (i : Fin H.e) (f : MvPolynomial (ι × ι) ℤ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (g : Matrix ι ι k),
        aeval (fun ij => g ij.1 ij.2) f ≠ 0 → H.pointPoly i g ≠ 0) := by
  obtain ⟨i,g,hg,hn⟩ := H.exists_pointPoly_ne
  obtain ⟨d,hd⟩ : ∃ d, coeff d (H.pointPoly i g.val) ≠ 0 := by
    by_contra! h
    apply hn
    ext d
    change coeff d (H.pointPoly i g.val) = coeff d 0
    rw [h, coeff_zero_apply]
  refine ⟨i, coeff d (H.pointPoly i unknownMat), ⟨g,hg,?_⟩, ?_⟩
  · erw [← H.specPointPoly i g.val, coeff_map_apply] at hd
    exact hd
  · intro k _ g' h e
    have : coeff d (H.pointPoly i g') = 0 := by rw [e, coeff_zero_apply]
    erw [← H.specPointPoly i g', coeff_map_apply] at this
    exact h this
lemma exists_margin :
    ∃ d : ℕ, ∀ {k : Type} [Field k] (g : Matrix ι ι k), H.pointPoly i g ≠ 0 →
      ∀ J, d + J < Nat.card k →
      ∃ pt : Mon (Coord ι ν) J → Coord ι ν → k, H.Sample pt ∧
        ∀ j, H.success i (pt j) (translate (pt j) g) ≠ 0 := by
  use (H.pointPoly i (unknownMat (R:=ℤ))).totalDegree
  intro k _ g hn J hj
  have hdeg : (H.pointPoly i g).totalDegree + J < Nat.card k := by
    rw [← H.specPointPoly i g]
    exact lt_of_le_of_lt (Nat.add_le_add_right (degreeMap _ _) J) hj
  obtain ⟨pt,hpt,hb⟩ := exists_basis_evalVec (span_evalVec_open _ hn (Or.inr hdeg))
  simp only [Set.mem_ofPred, eval_pointPoly] at hpt
  exact ⟨pt, ⟨fun j => (H.good_of_success i (hpt j)).1, hb⟩, hpt⟩
private def matPoly (z z' : Coord ι ν → R) : MvPolynomial (ι × ι) R :=
  H.success i (C ∘ z) (translate (C ∘ z') unknownMat)
private lemma evalMatPoly (z z' : Coord ι ν → R) (g : Matrix ι ι R) :
    eval (fun ij => g ij.1 ij.2) (H.matPoly i z z') =
      H.success i z (translate z' g) := by
  rw [matPoly, map_success, map_translate]
  congr 1
  · ext; simp
  · congr 1
    · ext; simp
    · ext; simp [unknownMat]
private lemma exists_matPolyDegree :
    ∃ d, ∀ {k : Type} [Field k] (z z' : Coord ι ν → k),
      (H.matPoly i z z').totalDegree ≤ d := by
  let p := H.matPoly i (X (R:=ℤ) ∘ Sum.inl) (X ∘ Sum.inr)
  use p.totalDegree
  intro k _ z z'
  let f := (aeval (R:=ℤ) (Sum.elim z z')).toRingHom
  have hp : MvPolynomial.map f p = H.matPoly i z z' := by
    unfold p matPoly
    rw [map_success, map_translate]
    congr 1
    · ext t : 1; simp [f]
    · congr 1
      · ext t : 1; simp [f]
      · ext s t : 2; simp [unknownMat]
  rw [← hp]
  exact degreeMap _ _
private lemma left_cover (d : ℕ)
    (hd : ∀ z z' : Coord ι ν → k, (H.matPoly i z z').totalDegree ≤ d)
    {Γ : Type} [Group Γ] (ρ : Γ →* GL ι k) (z : Coord ι ν → k) (σ₀ : Γ)
    (hn : H.success i z (translate z (ρ σ₀).val) ≠ 0) :
    ∃ τ : Mon (ι × ι) d → Γ, ∀ σ, ∃ j,
      H.success i z (translate z (ρ ((τ j * σ)⁻¹)).val) ≠ 0 := by
  obtain ⟨τ,hτ⟩ := exists_eval_sample
    (fun σ (ij : ι × ι) => (ρ (σ⁻¹)).val ij.1 ij.2) d
  use τ
  intro σ
  by_contra! hz
  specialize hτ _ (hd z (translate z (ρ σ⁻¹).val))
  simp only [evalMatPoly, ← translate_mul, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev] at hτ
  exact hn (by simpa using hτ hz (σ₀⁻¹ * σ⁻¹))
open MeasureTheory
open scoped Often
private lemma oftenLeftCover {α : Type} [Fintype α] [Nonempty α]
    (Γ : Subgroup GQ) (ho : IsOpen (Γ : Set GQ))
    (s : Set Γ) (hs : IsClopen s)
    (h : ∃ τ : α → Γ, ∀ σ, ∃ j, τ j * σ ∈ s) :
    Often ((↑(Γ.index * Fintype.card α) : ℝ)⁻¹) (fun σ => ∃ h : σ ∈ Γ, (⟨σ,h⟩ : Γ) ∈ s) := by
  obtain ⟨τ,hτ⟩ := h
  let t := Subtype.val '' s
  let pre (j : α) := ((τ j).val * ·) ⁻¹' t
  refine ⟨t, ⟨(Γ.isClosed_of_isOpen ho).isClosedMap_subtype_val _ hs.isClosed,
    ho.isOpenMap_subtype_val _ hs.isOpen⟩, ?_, ?_⟩
  · have hsub : (Γ : Set GQ) ⊆ ⋃ j, pre j := by
      intro σ hσ
      obtain ⟨j,hj⟩ := hτ ⟨σ,hσ⟩
      exact Set.mem_iUnion.mpr ⟨j,_,hj,rfl⟩
    rw [Nat.cast_mul, mul_inv, ← div_eq_mul_inv, div_le_iff₀' (by positivity),
      ← Often.mass_subgroup Γ ho]
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le pre).trans ?_)
    simp [Measure.real_def, pre, measure_preimage_mul]
  · rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨_,hσ⟩
public def Passes (K : IntermediateField ℚ ℂ) (C J : ℕ)
    (ρ : GK K →* GL ι k) : Prop :=
  ∃ (pt : Mon (Coord ι ν) J → Coord ι ν → k) (i : Fin H.e), H.Sample pt ∧
    ∀ j, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ GK K,
      H.success i (pt j) (translate (pt j) (ρ ((⟨σ,h⟩ : GK K)⁻¹)).val) ≠ 0
lemma motion_test (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ (f : MvPolynomial (ι × ι) ℤ) (d D : ℕ),
      (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) ∧
      (∀ {k : Type} [Field k] (ρ : GK K →* GL ι k),
        IsLocallyConstant ρ →
        (∃ σ, aeval (fun ij => (ρ σ).val ij.1 ij.2) f ≠ 0) →
        ∀ C J, D ≤ C → d + J < Nat.card k → H.Passes K C J ρ) := by
  obtain ⟨i,f,hf,hpoly⟩ := H.exists_test
  obtain ⟨d,hs⟩ := H.exists_margin i
  obtain ⟨d',hd⟩ := H.exists_matPolyDegree i
  refine ⟨f,d,(GK K).index * Fintype.card (Mon (ι × ι) d'),hf,?_⟩
  rintro k _ ρ hl ⟨σ,hσ⟩ C J hC hJ
  obtain ⟨pt,hpt,hne⟩ := hs _ (hpoly _ hσ) J hJ
  refine ⟨pt,i,hpt,?_⟩
  intro j
  let t := {g : GL ι k | H.success i (pt j) (translate (pt j) g.val) ≠ 0}
  have hl' : IsLocallyConstant (ρ ∘ Inv.inv) := hl.comp_continuous continuous_inv
  have hc : IsClopen ((ρ ∘ Inv.inv) ⁻¹' t) := ⟨⟨hl' tᶜ⟩, hl' t⟩
  refine (oftenLeftCover _ (isOpen_GK K) _ hc (H.left_cover i d' hd ρ _ σ (hne j))).mono ?_
    (fun _ => id)
  have : 0 < (GK K).index := by rw [index_GK]; exact Module.finrank_pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast hC)
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- Exponential.Displacement.Amp
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp
open Matrix Lens PolyAction
open scoped Kronecker
variable {ι ν R S : Type} [CommRing R] [CommRing S] {J : ℕ}
section signature
variable [Fintype ι]
public def input (P : Pair ι R) (z : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block z * P.N) (P.d • (z ∘ Sum.inr))
public def signature (P : Pair ι R) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) : R :=
  P.d ^ (J - m.val.degree) * evalVec J (input P z) m
lemma map_signature (f : R →+* S) (P : Pair ι R) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    f (signature P z m) = signature (P.map f) (f ∘ z) m := by
  have h : f ∘ input P z = input (P.map f) (f ∘ z) := by
    apply coord_ext
    · exact Matrix.map_mul
    · intro; exact _root_.map_mul _ _ _
  rw [signature, signature, _root_.map_mul, _root_.map_pow, map_evalVec, ← h]; rfl
lemma signature_along [DecidableEq ι] {P Q : Pair ι R} {g : GL ι R} {c : R}
    (h : Along g c P Q) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) :
    signature Q z m = c ^ J * signature P (translate z g.val) m := by
  have : input Q z = c • input P (translate z g.val) := by
    apply coord_ext
    · change block z * Q.N = c • (block z * g.val * P.N)
      rw [h.N, Matrix.mul_smul, Matrix.mul_assoc]
    · intro j
      change Q.d * _ = c * (P.d * _)
      rw [h.d, mul_assoc]; rfl
  rw [signature, signature, h.d, this, mul_pow, evalVec_smul, mul_mul_mul_comm,
    ← pow_add, Nat.sub_add_cancel m.2]
lemma signature_focus [DecidableEq ι] {P : Pair ι R} (h : Focused P) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    signature P z m = P.d ^ J * evalVec J z m := by
  have : input P z = P.d • z := by
    refine coord_ext ?_ (fun _ => rfl)
    change block z * P.N = P.d • block z
    rw [h.N, Matrix.mul_smul, Matrix.mul_one]
  rw [signature, this, evalVec_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel m.2]
end signature
variable [DecidableEq ι] [DecidableEq ν]
variable (ν) in
public def shape (P : Pair ι R) : Matrix (Coord ι ν) (Coord ι ν) R :=
  fromBlocks (1 ⊗ₖ P.Nᵀ) 0 0 (P.d • (1 : Matrix ν ν R))
lemma map_shape (f : R →+* S) (P : Pair ι R) : (shape ν P).map f = shape ν (P.map f) := by
  ext (_|_) (_|_) <;> simp [shape, one_apply, apply_ite f]
variable [Fintype ι] [Fintype ν]
lemma shape_mulVec (P : Pair ι R) (z : Coord ι ν → R) :
    shape ν P *ᵥ z = input P z := by
  ext (⟨i, j⟩|i)
  · simp [shape, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      one_apply, ite_mul, input, block, mul_apply, mul_comm]
  · simp [shape, mulVec, dotProduct, one_apply, ite_mul, input]
public def row (P : Pair ι R) (m : Mon (Coord ι ν) J) : Mon (Coord ι ν) J → R :=
  P.d ^ (J - m.val.degree) • affMat J (shape ν P) 0 m
lemma dot_row (P : Pair ι R) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) :
    evalVec J z ⬝ᵥ row P m = signature P z m := by
  rw [row, dotProduct_comm, smul_dotProduct]
  change _ * (affMat J (shape ν P) 0 *ᵥ evalVec J z) m = _
  rw [affMat_mulVec_evalVec_linear, shape_mulVec]
  rfl
lemma map_row (f : R →+* S) (P : Pair ι R) (m n : Mon (Coord ι ν) J) :
    f (row P m n) = row (P.map f) m n := by
  have : f (affMat J (shape ν P) 0 m n) = affMat J (shape ν (P.map f)) 0 m n := by
    rw [← map_shape, ← map_affMat_linear]
    rfl
  rw [row, Pi.smul_apply, smul_eq_mul, _root_.map_mul, _root_.map_pow, this]
  rfl
variable {κ : Type} (B : Pair ι (MvPolynomial κ ℤ))
variable (ν) in
public def factor : ℕ :=
  B.d.totalDegree + Finset.univ.sup (fun i => Finset.univ.sup
    (fun j => (shape ν B i j).totalDegree))
variable (ν) in
public def order (J : ℕ) : ℕ := J * factor ν B
public def carrier (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun n => coeffVec _ (row B m n))
lemma degree_row (m n : Mon (Coord ι ν) J) : (row B m n).totalDegree ≤ order ν B J := by
  rw [order, factor, mul_add]
  refine (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    (totalDegree_affMat_le ?_ (by simp) _ _))
  intro i j
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
variable [Fintype κ]
lemma carrier_mulVec (m : Mon (Coord ι ν) J) (w : κ → R) :
    (carrier B m).map (Int.castRingHom R) *ᵥ evalVec (order ν B J) w =
      row (B.map (beval w)) m := by
  funext n
  rw [← map_row]
  exact map_coeffVec_dotProduct (Int.castRingHom R) w (degree_row B m n)
public def lift {α : Type} [DecidableEq α] (j : α × Mon (Coord ι ν) J) :
    Matrix (α × Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun i n => if i.1 = j.1 then carrier B j.2 i.2 n else 0)
variable {α : Type} [DecidableEq α]
omit [Fintype κ] in
lemma lift_vecMul [Fintype α] (j : α × Mon (Coord ι ν) J)
    (v : α × Mon (Coord ι ν) J → R) :
    v ᵥ* (lift B j).map (Int.castRingHom R) =
      (fun i => v (j.1, i)) ᵥ* (carrier B j.2).map (Int.castRingHom R) := by
  funext n
  simp [lift, vecMul, dotProduct, Fintype.sum_prod_type, apply_ite Int.cast,
    mul_ite]
variable (ν) in
omit [Fintype κ] in
open scoped MvPolynomialNorm in
lemma lift_bound : ∃ C : ℕ, ∀ {α : Type} [DecidableEq α] {J : ℕ}
    (j i : α × Mon (Coord ι ν) J) (n),
      |(lift B j i n : ℝ)| ≤ Real.exp (J * (C : ℝ)) := by
  obtain ⟨r, hr⟩ := (Set.finite_range
    (fun ij : Coord ι ν × Coord ι ν => ‖shape ν B ij.1 ij.2‖)).bddAbove
  let D := max 1 (max ‖B.d‖ r)
  have hD : 1 ≤ D := le_max_left ..
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : ‖B.d‖ ≤ D := le_max_of_le_right (le_max_left ..)
  have hshape (i j) : ‖shape ν B i j‖ ≤ D :=
    (hr (Set.mem_range.mpr ⟨(i, j), rfl⟩)).trans (le_max_of_le_right (le_max_right ..))
  obtain ⟨C, hC⟩ := exists_nat_gt (D * ((Fintype.card (Coord ι ν) + 1 : ℝ) * D))
  use C
  intro α _ J j i n
  rw [lift, of_apply]
  split
  case isFalse => simpa using Real.exp_nonneg _
  rw [← Int.norm_eq_abs, Real.exp_nat_mul]
  refine (MvPolynomial.norm_coeff_le _ _).trans ?_
  rw [row, Pi.smul_apply, smul_eq_mul]
  refine (norm_mul_le ..).trans ?_
  refine (mul_le_mul ?_ (norm_affMat_le hD hshape (by simp [hD']) _ _)
    (norm_nonneg _) (pow_nonneg hD' J)).trans ?_
  · exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le ..)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC.le.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) _
lemma carrier_signature (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) (w : κ → R) :
    (evalVec J z ᵥ* (carrier B m).map (Int.castRingHom R)) ⬝ᵥ evalVec (order ν B J) w =
      signature (B.map (beval w)) z m := by
  rw [← dotProduct_mulVec, carrier_mulVec, dot_row]
variable {k : Type} [Field k]
private lemma row_ext {σ : Type} [Fintype σ] {v v' : Mon σ J → k}
    (hc : J < Nat.card k) (h : ∀ z, v ⬝ᵥ evalVec J z = v' ⬝ᵥ evalVec J z) : v = v' := by
  have hall (x) : v ⬝ᵥ x = v' ⬝ᵥ x := by
    have hx := Submodule.mem_top (R := k) (x := x)
    rw [← span_evalVec_open 1 one_ne_zero (.inr (by simpa))] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨_, _, rfl⟩ := hx; exact h _
    | zero => simp
    | add _ _ _ _ i j => rw [dotProduct_add, i, j, dotProduct_add]
    | smul _ _ _ i => rw [dotProduct_smul, i, dotProduct_smul]
  classical
  funext i
  simpa using hall (Pi.single i 1)
lemma active [Fintype α] (hc : J < Nat.card k) {w : κ → k}
    (h : Focused (B.map (beval w))) (j : α × Mon (Coord ι ν) J) :
    (lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w =
      Pi.single j ((B.map (beval w)).d ^ J) := by
  have hr : row (B.map (beval w)) j.2 = Pi.single j.2 ((B.map (beval w)).d ^ J) := by
    apply row_ext hc
    intro z
    rw [dotProduct_comm, dot_row, signature_focus h, single_dotProduct]
  have hd (v : α × Mon (Coord ι ν) J → k) :
      v ⬝ᵥ ((lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w) =
        v ⬝ᵥ Pi.single j ((B.map (beval w)).d ^ J) := by
    rw [dotProduct_mulVec, lift_vecMul, ← dotProduct_mulVec, carrier_mulVec, hr,
      dotProduct_single, dotProduct_single]
  funext i
  simpa only [single_dotProduct, one_mul] using hd (Pi.single i 1)
lemma shift [Fintype α] (hc : order ν B J < Nat.card k) {M : Matrix κ κ k}
    {g : GL ι k} {c : k}
    (h : ∀ w, Along g c (B.map (beval w)) (B.map (beval (M *ᵥ w))))
    (j : α × Mon (Coord ι ν) J) (z : Coord ι ν → k) (v : α → k) :
    (((fun i => v i.1 * evalVec J z i.2) ᵥ* (lift B j).map (Int.castRingHom k)) ᵥ*
      affMat (order ν B J) M 0) =
    c ^ J • ((fun i => v i.1 * evalVec J (translate z g.val) i.2) ᵥ*
      (lift B j).map (Int.castRingHom k)) := by
  apply row_ext hc
  intro w
  rw [← dotProduct_mulVec, affMat_mulVec_evalVec_linear, lift_vecMul, lift_vecMul]
  change ((v j.1 • evalVec J z) ᵥ* _) ⬝ᵥ _ = (c ^ J •
    ((v j.1 • evalVec J (translate z g.val)) ᵥ* _)) ⬝ᵥ _
  rw [smul_vecMul, smul_vecMul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    carrier_signature, carrier_signature, signature_along (h w), smul_comm (c ^ J)]
  rfl
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp
end
end

-- Curves.Integrals.PathMatrix
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set
variable {α : Type} (p : α ↪ ℂ)
public def poleDomain : Set ℂ := (Set.range p)ᶜ
theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]
theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a
theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl
public instance [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)
public instance [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance
public def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)
theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl
public abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ
public def ordinaryRat (x y : poleDomain p) (n : ℕ) : Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (Set.range (fun γ : πpath x y => poleHolonomy p (.fin n) γ))
theorem poleHolonomy_mem {x y : poleDomain p} (n : ℕ) (γ : πpath x y) :
    poleHolonomy p (.fin n) γ ∈ ordinaryRat p x y n :=
  Submodule.subset_span ⟨γ, rfl⟩
section
open MixedTate Matrix
variable [DecidableEq α] [Finite α] {n : ℕ}
public def wordColumn (P : TMatrix (Word α n)) (j : Word α n) : TWords ℂ α n :=
  ⟨fun w => P.P w j⟩
theorem wordColumn_coeff (P : TMatrix (Word α n)) (j w : Word α n) :
    wordColumn P j w = P.P w j :=
  (Series.coeff_eq _ w).symm
public structure IsWordMatrix (V : Submodule ℚ (TWords ℂ α n)) (P : TMatrix (Word α n)) : Prop where
  deg (w : Word α n) : P.deg w = w.val.length
  span : Submodule.span ℚ (Set.range (wordColumn P)) = V
public abbrev IsPathMatrix (x y : poleDomain p) (n : ℕ) (P : TMatrix (Word α n)) : Prop :=
  IsWordMatrix (ordinaryRat p x y n) P
namespace IsWordMatrix
variable {V : Submodule ℚ (TWords ℂ α n)} {P : TMatrix (Word α n)}
theorem column_mem (h : IsWordMatrix V P) (i) : wordColumn P i ∈ V :=
  h.span ▸ Submodule.subset_span ⟨i, rfl⟩
theorem coeff_sum (P : TMatrix (Word α n)) (c : Word α n → ℚ) :
    (∑ i, c i • wordColumn P i).coeff =
      P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  funext w
  rw [Series.coeff_eq]
  simp only [Series.sum_apply, Series.smul_apply, wordColumn_coeff,
    Matrix.mulVec, dotProduct, Rat.smul_def, mul_comm]
theorem mem_iff (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∃ c : Word α n → ℚ, v.coeff = P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  rw [← h.span, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [← coeff_sum, Series.coeff_injective.eq_iff, eq_comm]
theorem mem_iff' (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∀ i, ((P.P⁻¹).val *ᵥ v.coeff) i ∈ Set.range (fun c : ℚ => (c : ℂ)) := by
  rw [h.mem_iff]
  constructor
  · rintro ⟨c, e⟩ i
    rw [e, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    rw [funext hc, mulVec_mulVec, Units.mul_inv, one_mulVec]
end IsWordMatrix
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Groups.RSys.Hom
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
lemma dR_eq_iff {f d : Matrix m n ℂ} :
    X.dR Y f = d ↔ d * X.P.val = Y.P.val * f := by
  rw [dR, gl_mul_inv_eq, eq_comm]
lemma dR_comm (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f :=
  (X.dR_eq_iff Y).mp rfl
lemma dR_comm_inv (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f :=
  msq_inv (X.dR_comm Y f)
lemma dR_add (f g : Matrix m n ℂ) :
    X.dR Y (f + g) = X.dR Y f + X.dR Y g := by
  simp only [dR, Matrix.mul_add, Matrix.add_mul]
lemma dR_smul (c : ℂ) (f : Matrix m n ℂ) :
    X.dR Y (c • f) = c • X.dR Y f := by
  simp only [dR, Matrix.mul_smul, Matrix.smul_mul]
public def dREquiv : Matrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ where
  toFun := X.dR Y
  map_add' := X.dR_add Y
  map_smul' := X.dR_smul Y
  invFun := fun d => (Y.P⁻¹).val * (d * X.P.val)
  left_inv f := by simp only [dR_comm, gl_inv_mul_cancel_left]
  right_inv d := by simp only [dR_eq_iff, gl_mul_inv_cancel_left]
lemma dR_injective : Injective (X.dR Y) := (X.dREquiv Y).injective
lemma dR_surjective : Surjective (X.dR Y) := (X.dREquiv Y).surjective
@[simp]
lemma dR_zero : X.dR Y 0 = 0 := map_zero (X.dREquiv Y)
lemma dR_neg (f : Matrix m n ℂ) : X.dR Y (-f) = -X.dR Y f :=
  map_neg (X.dREquiv Y) f
lemma dR_sub (f g : Matrix m n ℂ) :
    X.dR Y (f - g) = X.dR Y f - X.dR Y g :=
  map_sub (X.dREquiv Y) f g
@[simp]
lemma dR_one : X.dR X 1 = 1 :=
  (X.dR_eq_iff X).mpr (msq_id _)
lemma dR_mul (g : Matrix l m ℂ) (f : Matrix m n ℂ) :
    X.dR Z (g * f) = Y.dR Z g * X.dR Y f :=
  (X.dR_eq_iff Z).mpr (msq_comp (Y.dR_comm Z g) (X.dR_comm Y f))
lemma minj_dR {f : Matrix m n ℂ} :
    Injective (X.dR Y f).mulVec ↔ Injective f.mulVec := by
  rw [dR, minj_mul_iff_left (mbij_gl _), minj_mul_iff_right (minj_gl _)]
lemma msurj_dR {f : Matrix m n ℂ} :
    Surjective (X.dR Y f).mulVec ↔ Surjective f.mulVec := by
  rw [dR, msurj_mul_iff_left (msurj_gl _), msurj_mul_iff_right (mbij_gl _)]
lemma mbij_dR {f : Matrix m n ℂ} :
    Bijective (X.dR Y f).mulVec ↔ Bijective f.mulVec :=
  and_congr (X.minj_dR Y) (X.msurj_dR Y)
lemma exact_dR {f : Matrix m n ℂ} {g : Matrix l m ℂ} :
    Exact (X.dR Y f).mulVec (Y.dR Z g).mulVec ↔ Exact f.mulVec g.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← msq_glSub_range (X.dR_comm Y f),
    ← msq_glSub_ker (Y.dR_comm Z g), EmbeddingLike.apply_eq_iff_eq]
lemma dR_fromRows (f : Matrix m n ℂ) (g : Matrix l n ℂ) :
    X.dR (Y.sum Z) (fromRows f g) = fromRows (X.dR Y f) (X.dR Z g) :=
  (X.dR_eq_iff _).mpr (msq_fromRows (X.dR_comm Y f) (X.dR_comm Z g))
lemma dR_fromCols (f : Matrix l n ℂ) (g : Matrix l m ℂ) :
    (X.sum Y).dR Z (fromCols f g) = fromCols (X.dR Z f) (Y.dR Z g) :=
  (dR_eq_iff _ _).mpr (msq_fromCols (X.dR_comm Z f) (Y.dR_comm Z g))
lemma dR_fromBlocks (a : Matrix l n ℂ) (b : Matrix l m ℂ)
    (c : Matrix p n ℂ) (d : Matrix p m ℂ) :
    (X.sum Y).dR (Z.sum W) (fromBlocks a b c d) =
      fromBlocks (X.dR Z a) (Y.dR Z b) (X.dR W c) (Y.dR W d) := by
  rw [← fromRows_fromCols_eq_fromBlocks, dR_fromRows, dR_fromCols, dR_fromCols,
    fromRows_fromCols_eq_fromBlocks]
lemma dR_tens (f : Matrix m n ℂ) (g : Matrix p l ℂ) :
    (X.tens Z).dR (Y.tens W) (f ⊗ₖ g) = X.dR Y f ⊗ₖ Z.dR W g :=
  (dR_eq_iff _ _).mpr (msq_tens (X.dR_comm Y f) (Z.dR_comm W g))
lemma dR_dual (f : Matrix m n ℂ) :
    Y.dual.dR X.dual fᵀ = (X.dR Y f)ᵀ :=
  (dR_eq_iff _ _).mpr (msq_dual (X.dR_comm Y f))
lemma dR_changeFrames (b d : GL n ℂ) :
    X.dR (X.changeFrames b d) b.val = d.val := by
  rw [dR_eq_iff, changeFrames_P, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma twist_dR_eq_iff (σ : GalC) (f : Matrix m n ℂ) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * twist σ f := by
  let d := X.dR Y f
  have h : twist σ d * (twist σ X.P).val = (twist σ Y.P).val * twist σ f :=
    msq_map σ.toRingHom (X.dR_comm Y f)
  constructor
  · intro he
    change twist σ d = d at he
    rw [he] at h
    exact msq_mul (X.dR_comm_inv Y f) h
  · intro he
    apply mat_cancel_right (msurj_gl (twist σ X.P))
    refine h.trans (Eq.symm ?_)
    rw [← P_mul_jump, ← P_mul_jump, Units.val_mul, Units.val_mul]
    exact msq_mul (X.dR_comm Y f) he
variable {X Y Z W} {f : Matrix m n ℂ}
lemma twist_dR_eq_iff_of_rat (hr : IsRationalPoint ℚ f) (σ : GalC) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * f := by
  rw [twist_dR_eq_iff, hr σ (.rat σ)]
lemma IsHom.jump_comm (h : X.IsHom Y f) {σ : GalC} (hσ : Fixes σ K) :
    f * (X.jump σ).val = (Y.jump σ).val * f :=
  (twist_dR_eq_iff_of_rat h.rat σ).mp (h.rat_dR σ hσ)
lemma IsHom.gen_comm (h : X.IsHom Y f) (i : Gen K I) :
    f * (X.gen i).val = (Y.gen i).val * f := by
  cases i with
  | inl i => exact h.comm i
  | inr σ => exact h.jump_comm σ.property
lemma isHom_iff_gen :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.gen i).val = (Y.gen i).val * f :=
  ⟨fun h => ⟨h.rat, h.gen_comm⟩,
    fun ⟨hr, h⟩ => ⟨hr, fun σ hσ => (twist_dR_eq_iff_of_rat hr σ).mpr (h (.inr ⟨σ, hσ⟩)),
      fun i => h (.inl i)⟩⟩
lemma IsHom.of_gen {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.IsHom Y f := by
  rw [isHom_iff_gen]
  refine ⟨h.rat, fun i => ?_⟩
  obtain ⟨j, hX, hY⟩ := h' i
  rw [hX, hY]
  exact h.gen_comm j
lemma IsHom.of_reads {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f) {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.IsHom Y f :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm, (hY.read i).symm⟩
lemma isHom_zero (X : RSys K I n) (Y : RSys K I m) : X.IsHom Y 0 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_zero, fun _ => msq_zero ..⟩
lemma isHom_id (X : RSys K I n) : X.IsHom X 1 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_one, fun _ => msq_id _⟩
lemma isHom_id_iff {U : RSys K I n} :
    X.IsHom U 1 ↔ ∀ i, X.gen i = U.gen i := by
  simp only [isHom_iff_gen, isRationalPoint_one, true_and, Matrix.one_mul, Matrix.mul_one,
    Units.ext_iff]
lemma isHom_trivialSys_iff :
    (trivialSys K I n).IsHom (trivialSys K I m) f ↔ IsRationalPoint ℚ f := by
  simp [isHom_iff_gen]
namespace IsHom
lemma comp {g : Matrix l m ℂ} (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z (g * f) :=
  isHom_iff_gen.mpr ⟨hg.rat.mat_mul hf.rat,
    fun i => msq_comp (hg.gen_comm i) (hf.gen_comm i)⟩
lemma add {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f + g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.add hg.rat, fun i => ?_⟩
  rw [Matrix.add_mul, hf.gen_comm, hg.gen_comm, Matrix.mul_add]
lemma csmul (hf : X.IsHom Y f) {c : ℂ} (hc : IsRationalPoint ℚ c) :
    X.IsHom Y (c • f) := by
  rw [isHom_iff_gen]
  refine ⟨hc.csmul hf.rat, fun i => ?_⟩
  rw [Matrix.smul_mul, hf.gen_comm, Matrix.mul_smul]
lemma smul (hf : X.IsHom Y f) (q : ℚ) : X.IsHom Y (q • f) := by
  rw [← algebraMap_smul ℂ q f]
  exact hf.csmul (isRationalPoint_algebraMap _)
end IsHom
variable (X Y) in
public def homSpace : Submodule ℚ (Matrix m n ℂ) where
  carrier := {f | X.IsHom Y f}
  zero_mem' := X.isHom_zero Y
  add_mem' := IsHom.add
  smul_mem' q _ h := IsHom.smul h q
lemma mem_homSpace : f ∈ X.homSpace Y ↔ X.IsHom Y f := .rfl
namespace IsHom
lemma neg (hf : X.IsHom Y f) : X.IsHom Y (-f) :=
  (X.homSpace Y).neg_mem hf
lemma sub {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f - g) :=
  (X.homSpace Y).sub_mem hf hg
lemma finsetSum {ι : Type*} {s : Finset ι} {g : ι → Matrix m n ℂ}
    (h : ∀ i ∈ s, X.IsHom Y (g i)) : X.IsHom Y (∑ i ∈ s, g i) :=
  (X.homSpace Y).sum_mem h
lemma fromRows {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Z g) :
    X.IsHom (Y.sum Z) (fromRows f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromRows hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromRows (hf.gen_comm i) (hg.gen_comm i)
lemma fromCols {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom Y g) :
    (X.sum Z).IsHom Y (fromCols f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromCols hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromCols (hf.gen_comm i) (hg.gen_comm i)
lemma fromBlocks {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ}
    (ha : X.IsHom Z a) (hb : Y.IsHom Z b) (hc : X.IsHom W c) (hd : Y.IsHom W d) :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.fromCols hb).fromRows (hc.fromCols hd)
lemma sum {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.sum Z).IsHom (Y.sum W) (Matrix.fromBlocks f 0 0 g) :=
  hf.fromBlocks (isHom_zero ..) (isHom_zero ..) hg
lemma tens {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.tens Z).IsHom (Y.tens W) (f ⊗ₖ g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.kronecker hg.rat, fun i => ?_⟩
  rw [tens_gen, tens_gen, glTens_val, glTens_val]
  exact msq_tens (hf.gen_comm i) (hg.gen_comm i)
lemma dual (hf : X.IsHom Y f) : Y.dual.IsHom X.dual fᵀ := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.transpose, fun i => ?_⟩
  rw [dual_gen, dual_gen]
  exact msq_dual (hf.gen_comm i)
end IsHom
lemma isHom_dual_iff : Y.dual.IsHom X.dual fᵀ ↔ X.IsHom Y f :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma isHom_changeFrames_iff (b d : GL n ℂ) :
    X.IsHom (X.changeFrames b d) b.val ↔
      IsRationalPoint ℚ b ∧ IsRationalPoint K d := by
  rw [isRationalPoint_gl_iff, isRationalPoint_gl_iff, ← dR_changeFrames X b d]
  refine ⟨fun h => ⟨h.rat, h.rat_dR⟩, fun h => ⟨h.1, h.2, fun i => ?_⟩⟩
  rw [changeFrames_T, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma isHom_changeFrames {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) :
    X.IsHom (X.changeFrames b d) b.val :=
  (isHom_changeFrames_iff ..).mpr ⟨hb, hd⟩
lemma IsHom.exists_changeFrames {U : RSys K I n} {b : GL n ℂ}
    (h : X.IsHom U b.val) :
    ∃ d, IsRationalPoint K d ∧ U = X.changeFrames b d := by
  let d := U.P * b * X.P⁻¹
  refine ⟨d, isRationalPoint_gl_iff.mpr h.rat_dR, RSys.ext ?_ (funext fun i => ?_)⟩
  · rw [changeFrames_P]
    exact (show U.P * b * X.P⁻¹ * X.P * b⁻¹ = U.P by
      rw [inv_mul_cancel_right, mul_inv_cancel_right]).symm
  · rw [changeFrames_T, Units.ext_iff, Units.val_mul, Units.val_mul, h.comm,
      gl_mul_inv_cancel_right]
namespace IsHom
lemma cancel_left {g : Matrix l m ℂ} (hg : Y.IsHom Z g)
    (hi : Injective g.mulVec) (h : X.IsHom Z (g * f)) :
    X.IsHom Y f :=
  isHom_iff_gen.mpr
    ⟨hg.rat.mat_cancel_left hi h.rat,
      fun i => msq_cancel_left (hg.gen_comm i) hi (h.gen_comm i)⟩
lemma cancel_right {g : Matrix l m ℂ} (hf : X.IsHom Y f)
    (hs : Surjective f.mulVec) (h : X.IsHom Z (g * f)) :
    Y.IsHom Z g :=
  isHom_iff_gen.mpr
    ⟨hf.rat.mat_cancel_right hs h.rat,
      fun i => msq_cancel_right (hf.gen_comm i) hs (h.gen_comm i)⟩
lemma exists_inverse (hf : X.IsHom Y f) (hb : Bijective f.mulVec) :
    ∃ g : Matrix n m ℂ, Y.IsHom X g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨g, h1, h2⟩ := exists_mat_inverse hb
  exact ⟨g, hf.cancel_left hb.1 (h2.symm ▸ Y.isHom_id), h1, h2⟩
lemma inv {U : RSys K I n} {b : GL n ℂ} (h : X.IsHom U b.val) :
    U.IsHom X (b⁻¹).val :=
  h.cancel_left (minj_gl _) (by rw [Units.mul_inv]; exact U.isHom_id)
lemma lift {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hg : Z.IsHom Y g) (h : g.mulVecLin.range ≤ f.mulVecLin.range) :
    ∃ r : Matrix n l ℂ, Z.IsHom X r ∧ f * r = g := by
  obtain ⟨r, rfl⟩ := mat_range_lift h
  exact ⟨r, hf.cancel_left hi hg, rfl⟩
lemma desc {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hs : Surjective f.mulVec)
    (hg : X.IsHom Z g) (h : f.mulVecLin.ker ≤ g.mulVecLin.ker) :
    ∃ r : Matrix l m ℂ, Y.IsHom Z r ∧ r * f = g := by
  obtain ⟨r, rfl⟩ := mat_ker_desc hs h
  exact ⟨r, hf.cancel_right hs hg, rfl⟩
end IsHom
lemma Subquotient.of_mono_epi {p : Matrix l n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hp : X.IsHom Z p) (hs : Surjective p.mulVec) :
    Z.Subquotient Y :=
  ⟨.of n, X, f, p, hf, hi, hp, hs⟩
lemma Subquotient.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.Subquotient Y :=
  .of_mono_epi hf hi X.isHom_id msurj_one
lemma Subquotient.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.Subquotient X :=
  .of_mono_epi X.isHom_id minj_one hf hs
lemma Subquotient.refl (X : RSys K I n) : X.Subquotient X :=
  .of_mono X.isHom_id minj_one
lemma Subquotient.generatedBy (h : X.Subquotient Y) : X.GeneratedBy Y :=
  ⟨.x, h⟩
lemma GeneratedBy.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.GeneratedBy Y :=
  (Subquotient.of_mono hf hi).generatedBy
lemma GeneratedBy.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.GeneratedBy X :=
  (Subquotient.of_epi hf hs).generatedBy
lemma GeneratedBy.refl (X : RSys K I n) : X.GeneratedBy X :=
  (Subquotient.refl X).generatedBy
variable (X Y) in
public def Isomorphic : Prop :=
  ∃ f : Matrix m n ℂ, X.IsHom Y f ∧ Bijective f.mulVec
lemma IsHom.isomorphic (hf : X.IsHom Y f) (hb : Bijective f.mulVec) : X.Isomorphic Y :=
  ⟨f, hf, hb⟩
namespace Isomorphic
lemma refl (X : RSys K I n) : X.Isomorphic X := X.isHom_id.isomorphic mbij_one
lemma symm (h : X.Isomorphic Y) : Y.Isomorphic X := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg, h1, h2⟩ := hf.exists_inverse hb
  exact hg.isomorphic ⟨minj_of_leftInverse h2, msurj_of_rightInverse h1⟩
lemma trans (h : X.Isomorphic Y) (h' : Y.Isomorphic Z) : X.Isomorphic Z := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hg.comp hf).isomorphic (mbij_mul hg' hf')
lemma subquotient (h : X.Isomorphic Y) : X.Subquotient Y := by
  obtain ⟨_, hf, hb⟩ := h
  exact .of_mono hf hb.1
lemma gen_eq {U : RSys K I n} (h : ∀ i, X.gen i = U.gen i) :
    X.Isomorphic U :=
  (isHom_id_iff.mpr h).isomorphic mbij_one
lemma sum (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.sum Z).Isomorphic (Y.sum W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.sum hg).isomorphic (mbij_sum hf' hg')
lemma tens (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.tens Z).Isomorphic (Y.tens W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.tens hg).isomorphic (mbij_kronecker hf' hg')
lemma dual (h : X.Isomorphic Y) : X.dual.Isomorphic Y.dual := by
  obtain ⟨_, hf, hi, hs⟩ := h.symm
  exact hf.dual.isomorphic ⟨minj_transpose.mpr hs, msurj_transpose.mpr hi⟩
lemma eval (h : X.Isomorphic Y) (e : TensorExpr) :
    (X.eval e).Isomorphic (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact Isomorphic.refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Isomorphic
lemma Subquotient.card_le (h : X.Subquotient Y) :
    Fintype.card n ≤ Fintype.card m := by
  obtain ⟨_, _, i, p, _, hi, _, hp⟩ := h
  rw [← (surjective_mulVec_iff_rank p).mp hp]
  refine p.rank_le_card_width.trans ?_
  rw [← (injective_mulVec_iff_rank i).mp hi]
  exact i.rank_le_card_height
lemma Subquotient.isomorphic (h : X.Subquotient Y)
    (hle : Fintype.card m ≤ Fintype.card n) :
    X.Isomorphic Y := by
  obtain ⟨u, V, i, p, hi, hi', hp, hp'⟩ := h
  have h1 := (Subquotient.of_mono hi hi').card_le
  have h2 := (Subquotient.of_epi hp hp').card_le
  have his : Surjective i.mulVec :=
    (surjective_mulVec_iff_rank i).mpr (((injective_mulVec_iff_rank i).mp hi').trans
      (le_antisymm h1 (hle.trans h2)))
  have hpi : Injective p.mulVec :=
    (injective_mulVec_iff_rank p).mpr (((surjective_mulVec_iff_rank p).mp hp').trans
      (le_antisymm h2 (h1.trans hle)))
  exact (hp.isomorphic ⟨hpi, hp'⟩).symm.trans (hi.isomorphic ⟨hi', his⟩)
lemma Isomorphic.card_eq (h : X.Isomorphic Y) : Fintype.card n = Fintype.card m :=
  le_antisymm h.subquotient.card_le h.symm.subquotient.card_le
lemma isomorphic_iff_subquotient : X.Isomorphic Y ↔ X.Subquotient Y ∧ Y.Subquotient X :=
  ⟨fun h => ⟨h.subquotient, h.symm.subquotient⟩,
   fun h => h.1.isomorphic h.2.card_le⟩
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- MixedTate.TMatrix.Sys
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence.MixedTate
open Groups
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def TMatrix.toSys (p : TMatrix n) : HSys n where
  P := p.P
  T t := p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P
public def kummer (z : ℂ) : HSys (Fin 2) := (TMatrix.step 0 z).toSys
lemma kummer_P (z : ℂ) :
    (kummer z).P.val = !![tatePeriod, z; 0, 1] := by
  change (TMatrix.step _ _).P.val = _
  rw [TMatrix.step_P, zero_add, pow_one]
namespace TMatrix
variable (p : TMatrix n) (q : TMatrix m)
@[simp]
lemma toSys_P : p.toSys.P = p.P := rfl
lemma toSys_T (t : HT) :
    p.toSys.T t = p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P := rfl
lemma twist_toSys (k : ℤ) :
    (p.twist k).toSys = p.toSys.tateTwist hTate k := by
  have hp : (p.twist k).P = (tatePeriodUnit ^ k) • p.P := Units.ext (by
    rw [gl_smul_val, twist_val, Units.val_zpow_eq_zpow_val]; rfl)
  have hg (x : ℂˣ) :
      gradeUnit (p.twist k).deg x = (x ^ k) • gradeUnit p.deg x := Units.ext (by
    rw [gradeUnit_val, gl_smul_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (Units.ne_zero _), mul_comm])
  apply RSys.ext
  · rw [toSys_P, hp, RSys.tateTwist_P, gl1_hTate_P, toSys_P]
  · ext1 t
    rw [toSys_T, hp, hg, RSys.tateTwist_T, gl1_hTate_T, toSys_T,
      gl_smul_inv, gl_mul_smul, gl_smul_mul, gl_smul_mul,
      smul_inv_smul, gl_mul_smul, gl_smul_mul]
public def tate (k : ℤ) : TMatrix Unit where
  deg _ := k
  P := hTate.P ^ k
  triangular := by
    rintro ⟨⟩ ⟨⟩ _
    rw [if_pos rfl, ← gl1_val, map_zpow, gl1_hTate_P]
    simp
@[simp]
lemma tate_deg (k : ℤ) (i : Unit) : (tate k).deg i = k := rfl
lemma tate_P (k : ℤ) : (tate k).P = hTate.P ^ k := rfl
@[simp]
lemma tate_P_apply (k : ℤ) : (tate k).P () () = tatePeriod ^ k :=
  ((tate k).triangular _ _ le_rfl).trans (if_pos rfl)
lemma tate_toSys (k : ℤ) : (tate k).toSys = hTate.linePow k := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, gl_unit_comm _ (gradeUnit _ _), mul_assoc, inv_mul_cancel, mul_one]
  apply gl1.injective
  rw [RSys.linePow_T, map_zpow, gl1_hTate_T]
  exact Units.ext (by rw [gl1_val, gradeUnit_val, diagonal_apply_eq, tate_deg])
@[simp]
lemma tate_one_toSys : (tate 1).toSys = hTate := by rw [tate_toSys, RSys.linePow_one]
@[simp]
lemma tate_zero_toSys : (tate 0).toSys = RSys.unit qbar HT := by
  rw [tate_toSys, RSys.linePow_zero]
public def sum : TMatrix (n ⊕ m) where
  deg := Sum.elim p.deg q.deg
  P := glSum (p.P, q.P)
  triangular := by
    rintro (i|i) (j|j) hij
    · simpa [glSum_val] using p.triangular i j hij
    · simp [glSum_val]
    · simp [glSum_val]
    · simpa [glSum_val] using q.triangular i j hij
lemma sum_deg : (p.sum q).deg = Sum.elim p.deg q.deg := rfl
lemma sum_P : (p.sum q).P = glSum (p.P, q.P) := rfl
lemma grade_sum (x : ℂˣ) :
    gradeUnit (p.sum q).deg x = glSum (gradeUnit p.deg x, gradeUnit q.deg x) := by
  apply Units.ext
  rw [gradeUnit_val, glSum_val, gradeUnit_val, gradeUnit_val]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [diagonal_apply, sum_deg]
lemma sum_toSys : (p.sum q).toSys = p.toSys.sum q.toSys := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, sum_P, grade_sum, ← map_inv, ← map_mul, ← map_mul]
  rfl
public abbrev dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  p.toSys.dR q.toSys f
lemma dR_eq (f : Matrix m n ℂ) :
    p.dR q f = q.P.val * f * (p.P⁻¹).val := rfl
lemma dR_eq_iff (f d : Matrix m n ℂ) :
    p.dR q f = d ↔ q.P.val * f = d * p.P.val := by
  rw [dR_eq]
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma of_dR (f : Matrix m n ℂ) :
    (q.P⁻¹).val * p.dR q f * p.P.val = f := by
  rw [Matrix.mul_assoc, ← (p.dR_eq_iff q f _).mp rfl, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]
lemma dR_injective : Function.Injective (p.dR q) := by
  intro f g h
  rw [← of_dR p q f, h, of_dR]
lemma dR_mul_T (f : Matrix m n ℂ) (t : HT) :
    p.dR q (f * (p.toSys.T t).val) = p.dR q f * (gradeUnit p.deg ((t.1 * t.2)⁻¹)).val := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma dR_T_mul (f : Matrix m n ℂ) (t : HT) :
    p.dR q ((q.toSys.T t).val * f) = (gradeUnit q.deg ((t.1 * t.2)⁻¹)).val * p.dR q f := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
open scoped ComplexOrder in
lemma comm_iff (f : Matrix m n ℂ) :
    (∀ t, f * (p.toSys.T t).val = (q.toSys.T t).val * f) ↔
      ShiftHomog q.deg p.deg 0 (p.dR q f) := by
  simp_rw [← (dR_injective p q).eq_iff
    (a := f * (_ : Matrix n n ℂ)) (b := (_ : Matrix m m ℂ) * f), dR_mul_T, dR_T_mul, gradeUnit_val]
  constructor
  · intro h i j hij
    let u : ℂˣ := Units.mk0 2 (by norm_num)
    have e := congr($(h (u⁻¹, 1)) i j)
    simp only [mul_diagonal, diagonal_mul, mul_one, inv_inv, Units.val_zpow_eq_zpow_val] at e
    rw [mul_comm _ (p.dR q f i j)] at e
    by_contra hn
    have hmono := zpow_right_strictMono₀ (show (1 : ℂ) < u from one_lt_two)
    exact hij (sub_eq_zero.mpr (hmono.injective (mul_left_cancel₀ hn e)).symm)
  · intro h t
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [h hij, zero_mul, mul_zero]
variable {p q} {f : Matrix m n ℂ} {k : ℤ}
lemma dR_shiftGE_iff :
    ShiftGE q.deg p.deg k (p.dR q f) ↔ ShiftGE q.deg p.deg k f := by
  constructor
  · intro h
    rw [← of_dR p q f]
    exact (q.triangular_inv.ge.zero_mul h).mul_zero p.triangular.ge
  · intro h
    exact (q.triangular.ge.zero_mul h).mul_zero p.triangular_inv.ge
lemma dR_part (h : ShiftGE q.deg p.deg k f) :
    shiftPart q.deg p.deg k (p.dR q f) =
      (tatePeriod ^ k) • shiftPart q.deg p.deg k f := by
  have he := (q.triangular.ge.zero_mul h).part_mul p.triangular_inv.ge
  have he' := q.triangular.ge.part_mul h
  rw [zero_add] at he'
  rw [add_zero, he', q.triangular.part, p.triangular_inv.part] at he
  rw [dR_eq, he]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    mul_right_comm, shiftPart_apply]
  split
  · rw [← ‹_ = k›, zpow_sub₀ tatePeriod_ne_zero, _root_.inv_zpow, div_eq_mul_inv]
  · rw [mul_zero, mul_zero]
lemma dR_of_homog (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    p.dR q f = shiftPart q.deg p.deg 0 f := by
  simpa only [h.part_eq, _root_.zpow_zero, one_smul] using dR_part (dR_shiftGE_iff.mp h.ge)
lemma rat_dR_of_homog (hf : IsRationalPoint ℚ f)
    (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    IsRationalPoint ℚ (p.dR q f) := by
  rw [dR_of_homog h, isRationalPoint_matrix_iff]
  intro i j
  rw [shiftPart_apply]
  split
  · exact isRationalPoint_matrix_iff.mp hf i j
  · exact fun σ _ => map_zero σ
lemma isHom_iff :
    p.toSys.IsHom q.toSys f ↔
      IsRationalPoint ℚ f ∧ ShiftHomog q.deg p.deg 0 (p.dR q f) :=
  ⟨fun h => ⟨h.rat, (comm_iff p q f).mp h.comm⟩,
    fun ⟨hf,h⟩ => ⟨hf, (rat_dR_of_homog hf h).of_rat _, (comm_iff p q f).mpr h⟩⟩
lemma isHom_of_period (d : Matrix m n ℂ) (hf : IsRationalPoint ℚ f)
    (hd : ShiftHomog q.deg p.deg 0 d) (hp : q.P.val * f = d * p.P.val) :
    p.toSys.IsHom q.toSys f :=
  isHom_iff.mpr ⟨hf, ((dR_eq_iff ..).mpr hp).symm ▸ hd⟩
lemma shiftGE_of_isHom (h : p.toSys.IsHom q.toSys f) : ShiftGE q.deg p.deg 0 f :=
  dR_shiftGE_iff.mp (isHom_iff.mp h).2.ge
lemma dR_of_isHom (h : p.toSys.IsHom q.toSys f) :
    p.dR q f = shiftPart q.deg p.deg 0 f :=
  dR_of_homog (isHom_iff.mp h).2
lemma rat_dR_of_isHom (h : p.toSys.IsHom q.toSys f) : IsRationalPoint ℚ (p.dR q f) :=
  rat_dR_of_homog h.rat (isHom_iff.mp h).2
lemma dR_sv (h : p.toSys.IsHom q.toSys f) :
    p.dR q f * p.sv = q.sv * p.dR q f :=
  sv_intertwine p q _ f (isHom_iff.mp h).2 ((dR_eq_iff ..).mp rfl).symm
    (rat_dR_of_isHom h Complex.conjAe.toRingEquiv (.rat _))
    (h.rat Complex.conjAe.toRingEquiv (.rat _))
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- Exponential.Displacement.Light
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Lens Arith Drive Groups Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
section
variable (D : Derivation ℚ ℂ ℂ)
private def Jet (P : MvPolynomial Unit ℂ) (z : ℂ) : Prop :=
  constantCoeff P = z ∧ constantCoeff (pderiv () P) = D z
private lemma jet_mul {P Q : MvPolynomial Unit ℂ} {z w : ℂ} (hP : Jet D P z)
    (hQ : Jet D Q w) : Jet D (P * Q) (z * w) := by
  simp [Jet, hP.1, hP.2, hQ.1, hQ.2, Derivation.leibniz]
private lemma jet_monoEval {τ : Type} {p : τ → MvPolynomial Unit ℂ} {z : τ → ℂ}
    (hp : ∀ i, Jet D (p i) (z i)) (m : τ →₀ ℕ) :
    Jet D (monoEval m p) (monoEval m z) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [Jet]
  | add _ _ i j => rw [monoEval_add, monoEval_add]; exact jet_mul D i j
  | single a b =>
    rw [monoEval_single, monoEval_single]
    induction b with
    | zero => simp [Jet]
    | succ b i => rw [pow_succ, pow_succ]; exact jet_mul D i (hp _)
private lemma derivative_mem {τ : Type} [Fintype τ] {F : IntermediateField ℚ ℂ}
    (z : τ → ℂ) (v : Mon τ J → ℂ)
    (h : ∀ t ∈ F, evalVec J (z + t • (D ∘ z)) ⬝ᵥ v ∈ F) :
    (D ∘ evalVec J z) ⬝ᵥ v ∈ F := by
  let p : τ → MvPolynomial Unit ℂ := fun i => C (z i) + X () * C (D (z i))
  have hp (i) : Jet D (p i) (z i) := by simp [Jet, p]
  let P := ∑ m, C (v m) * evalVec J p m
  rw [dotProduct_comm]
  have : v ⬝ᵥ (D ∘ evalVec J z) = coeff (Finsupp.single () 1) P := by
    refine (Finset.sum_congr rfl ?_).trans (coeff_sum ..).symm
    intro m _
    have := (jet_monoEval D hp m.val).2
    rw [constantCoeff_eq, coeff_pderiv] at this
    rw [coeff_C_mul]
    congr 1
    simpa [evalVec_eq] using this.symm
  rw [this]
  apply coeff_mem_of_eval_mem F.toSubmodule
  intro x
  let r := algebraMap ℚ ℂ ∘ x
  have e : (fun i => eval r (p i)) = z + r () • (D ∘ z) := by funext; simp [p]
  specialize h (r ()) (F.algebraMap_mem _)
  change eval r P ∈ F
  simp only [P, _root_.map_sum, _root_.map_mul, eval_C, map_evalVec, e]
  rwa [dotProduct_comm] at h
end
private lemma segment {F : IntermediateField ℚ ℂ} {a b t : ℂ}
    (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) (p : H.Lane i) {l : ℕ} (hl : l ≤ N) :
    ∃ v : H.Key J → ℂ,
      (fun m => (H.ev t ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) (p, m)) =
        b ^ l • v ∧
      ∀ u, evalVec J x ⬝ᵥ u ∈ F → (H.D ∘ evalVec J x) ⬝ᵥ u ∈ F → v ⬝ᵥ u ∈ F := by
  have hyp : y ^ l = b ^ l * a ^ l := by rw [hy, mul_pow, mul_comm]
  have h := F.mul_mem (pow_mem ha l) (pow_mem ht p.val)
  cases i with
  | none =>
    refine ⟨(a ^ l * t ^ p.val) • evalVec J x, ?_, ?_⟩
    · funext m
      refine (H.ev_matA hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu _
      rw [smul_dotProduct]
      exact F.mul_mem h hu
  | some i =>
    refine ⟨(a ^ l * t ^ p.val) • ((t^(H.e+1) - (l:ℂ)*t) • evalVec J x -
      H.D ∘ evalVec J x), ?_, ?_⟩
    · funext m
      refine (H.ev_matB hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu hu'
      rw [smul_dotProduct, sub_dotProduct, smul_dotProduct]
      exact F.mul_mem h (F.sub_mem (F.mul_mem (F.sub_mem (pow_mem ht _)
        (F.mul_mem (F.natCast_mem _) ht)) hu) hu')
private lemma derivative_translate {F : IntermediateField ℚ ℂ}
    (P : Matrix ι ι ℂ) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (hx : x = translate z P)
    (v : Mon (Coord ι ν) J → ℂ)
    (h : ∀ w, (∀ i, w i ∈ F) → evalVec J (translate w P) ⬝ᵥ v ∈ F) :
    (H.D ∘ evalVec J x) ⬝ᵥ v ∈ F := by
  apply derivative_mem
  intro t ht
  let u := H.L.map (Int.castRingHom ℂ) *ᵥ z
  have : x + t • (H.D ∘ x) = translate (z + t • u) P := by
    have e : H.D ∘ x = translate u P :=
      H.D_x.trans ((congrArg ((H.L.map (Int.castRingHom ℂ)).mulVec) hx).trans (H.equivariance _ _))
    refine (congrArg₂ (fun v w => v + t • w) hx e).trans (coord_ext ?_ (fun _ => rfl))
    change block z * P + t • (block u * P) = (block z + t • block u) * P
    rw [Matrix.add_mul, Matrix.smul_mul]
  rw [this]
  exact h _ (fun _ => F.add_mem (hz _) (F.mul_mem ht (F.sum_mem (fun _ _ =>
    F.mul_mem (F.intCast_mem _) (hz _)))))
open Amp
variable [DecidableEq ν] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {F K : IntermediateField ℚ ℂ} {σ : Scale}
private def SmallPair (F : IntermediateField ℚ ℂ) (Q : Pair ι ℂ) :=
  Q.d ∈ F ∧ ∀ i j, Q.N i j ∈ F
private def Samples (F : IntermediateField ℚ ℂ) (P : GL ι ℂ) (M : GL κ ℂ) (c : ℂ)
    (B : Pair ι (MvPolynomial κ ℤ)) : Prop :=
  ∀ r : κ → ℚ, ∃ Q, SmallPair F Q ∧ Along P c
    (B.map (beval ((M⁻¹).val *ᵥ (algebraMap ℚ ℂ ∘ r)))) Q
variable {P : GL ι ℂ} {M : GL κ ℂ} {c : ℂ} {B : Pair ι (MvPolynomial κ ℤ)}
omit [DecidableEq ι] [DecidableEq ν] in
private lemma signature_mem {Q : Pair ι ℂ} (h : SmallPair F Q)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (m : Mon (Coord ι ν) J) :
    signature Q z m ∈ F := by
  have hi : ∀ i, input Q z i ∈ F := by
    rintro (⟨i,j⟩|i)
    · exact F.sum_mem (fun _ _ => F.mul_mem (hz _) (h.2 _ _))
    · exact F.mul_mem h.1 (hz _)
  rw [signature, evalVec_prod]
  exact F.mul_mem (pow_mem h.1 _) (prod_mem (fun _ _ => pow_mem (hi _) _))
private def response (B : Pair ι (MvPolynomial κ ℤ)) (M : GL κ ℂ) (c : ℂ)
    (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℂ :=
  c ^ J • ((carrier B m).map (Int.castRingHom ℂ) *
    affMat (order ν B J) (M⁻¹).val 0)
private lemma response_small (h : Samples F P M c B) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (n) :
    (evalVec J (translate z P.val) ᵥ* response B M c m) n ∈ F := by
  apply mem_of_sum_evalVec_mem F.toSubmodule
  intro r
  simp only [Algebra.smul_def, map_evalVec]
  change evalVec _ (algebraMap ℚ ℂ ∘ r) ⬝ᵥ (evalVec J _ ᵥ* response B M c m) ∈ F
  obtain ⟨Q, hs, ha⟩ := h r
  rw [dotProduct_comm, response, vecMul_smul, smul_dotProduct, smul_eq_mul,
    ← vecMul_vecMul, ← dotProduct_mulVec, affMat_mulVec_evalVec_linear, carrier_signature,
    ← signature_along ha]
  exact signature_mem hs z hz m
private lemma response_mul (m : Mon (Coord ι ν) J) :
    response B M c m * affMat (order ν B J) M.val 0 =
      c ^ J • (carrier B m).map (Int.castRingHom ℂ) := by
  rw [response, Matrix.smul_mul, Matrix.mul_assoc, ← affMat_mul_linear, Units.inv_mul,
    affMat_one, Matrix.mul_one]
private lemma response_law (h : Samples F P M c B)
    {a b t : ℂ} (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F)
    (hx : x = translate z P.val) (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) {l : ℕ} (hl : l ≤ N) (j : H.Arg J i) :
    ∃ u, (∀ n, u n ∈ F) ∧ b ^ l • (u ᵥ* affMat (order ν B J) M.val 0) =
      ((c ^ J • H.ev t) ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ) := by
  obtain ⟨v, hv, hv'⟩ := H.segment (J := J) hy ha ht i j.1 hl
  refine ⟨v ᵥ* response B M c j.2, fun n => ?_, ?_⟩
  · let u := fun i => response B M c j.2 i n
    have hs (w : Coord ι ν → ℂ) (hw : ∀ i, w i ∈ F) :
        evalVec J (translate w P.val) ⬝ᵥ u ∈ F := response_small h _ w hw n
    have hx' : evalVec J x ⬝ᵥ u ∈ F := (congrArg (evalVec J) hx).symm ▸ hs z hz
    exact hv' u hx' (H.derivative_translate _ z hz hx _ hs)
  · rw [vecMul_vecMul, response_mul, vecMul_smul, smul_vecMul, smul_vecMul, lift_vecMul, hv,
      smul_vecMul, smul_comm]
variable {focus : κ → ℤ}
private lemma samples_of_lens {I : Type*} {Y : RSys qbar I κ} {A : RSys qbar I ι}
    (σ : Scale) (L : LensAt Y A focus) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ t ∈ T, t ∈ σ.S) ∧
      ∀ F : IntermediateField ℚ ℂ, (∀ t ∈ T, t ∈ F) → ∃ c : ℂ, c ≠ 0 ∧
        Samples F (GeneralLinearGroup.map σ.ι.toRingHom A.P)
          (GeneralLinearGroup.map σ.ι.toRingHom Y.P) c L.B := by
  let g := algebraMap qbar ℂ
  let p : Option (ι × ι) → MvPolynomial κ qbar :=
    fun i => i.elim L.R.d (fun ij => L.R.N ij.1 ij.2)
  refine ⟨g '' (⋃ i, ((p i).coeffs : Set qbar)), (Set.finite_iUnion
    (fun _ => Finset.finite_toSet _)).image _, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact σ.S.algebraMap_mem _
  intro F hF
  obtain ⟨c, hc, h⟩ := L.alongP
  refine ⟨σ.ι c, (map_ne_zero _).mpr hc, ?_⟩
  intro r
  let f := σ.ι.toRingHom
  let r' := algebraMap ℚ ℂ ∘ r
  have hr : f ∘ r' = r' := by ext; simp [r']
  specialize h ((Y.P⁻¹).val *ᵥ r')
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
  have ha := h.map f
  have e : f ∘ ((Y.P⁻¹).val *ᵥ r') =
      (GeneralLinearGroup.map f Y.P)⁻¹.val *ᵥ r' := by
    funext i
    change f (((Y.P⁻¹).val *ᵥ r') i) = (((Y.P⁻¹).val.map f) *ᵥ r') i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, Matrix.map_apply, show f (r' j) = r' j from congrFun hr j]
  rw [Pair.map_beval, e] at ha
  refine ⟨_, ?_, ha⟩
  have hm (i) : f (eval₂ g r' (p i)) ∈ F := by
    rw [eval₂_eq, _root_.map_sum]
    refine F.sum_mem (fun m hm => ?_)
    rw [_root_.map_mul, _root_.map_prod]
    refine F.mul_mem ?_ (prod_mem (fun j _ => ?_))
    · change σ.ι (algebraMap qbar ℂ _) ∈ _
      rw [σ.ι.commutes]
      exact hF _ ⟨_, Set.mem_iUnion.mpr ⟨i, coeff_mem_coeffs m (mem_support_iff.mp hm)⟩, rfl⟩
    · rw [_root_.map_pow, show f (r' j) = r' j from congrFun hr j]
      exact pow_mem (F.algebraMap_mem _) _
  exact ⟨hm none, fun i j => hm (some (i,j))⟩
public def LightCoordination : Prop :=
  ∀ (σ : Scale) (β : qbar) (T : Set ℂ), T.Finite → (∀ t ∈ T, t ∈ σ.S) →
    ∃ K F : IntermediateField ℚ ℂ, NumberField K ∧ (β : ℂ) ∈ K ∧ ¬ (F : Set ℂ).Countable ∧
      (∀ t ∈ T, t ∈ F) ∧
      ∀ z ∈ F, ∃ v, σ.Light v ∧ σ.Rep v z ∧ ∀ᶠ r in σ.ultra, v r ∈ K
variable {H} {base : IntermediateField ℚ ℂ}
public structure Kit (V : Vertex base κ) (focus : κ → ℤ)
    (B : Pair ι (MvPolynomial κ ℤ)) (K : IntermediateField ℚ ℂ) (S : H.Schedule) where
  σ : Scale
  β : qbar
  mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ S.b, V.HasDecks False 1 c
  card : Nat.card κ ≤ S.b
  cardMon : Nat.card (Mon κ (order ν B S.J)) ≤ S.b
  bound : order ν B S.J ≤ S.b
  focus_le (r) : (focus r).natAbs ≤ S.b
  bound_lift (i : H.Island) (j a : H.Arg S.J i) (n) :
    |(Amp.lift B j a n : ℝ)| ≤ Real.exp S.b
  ev : H.Space S.J S.N → ℂ
  u : (i : H.Island) → Fin S.L → H.Arg S.J i → Mon κ (order ν B S.J) → ℂ
  indep : LinearIndependent ℚ ev
  light (i k j n) : ∃ v, σ.Light v ∧ σ.Rep v (u i k j n) ∧ ∀ᶠ r in σ.ultra, v r ∈ K
  law (i k j) :
    σ.ι (Complex.exp β) ^ S.time i k •
        (u i k j ᵥ* affMat (order ν B S.J) (V.P.val.map σ.ι) 0) =
      (ev ᵥ* (H.mat S.J S.N (S.time i k) i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ)
variable {V : Vertex base κ}
public def Kit.make [NumberField base] [NumberField K] {S : H.Schedule}
    (W : Kit V focus B K S) : Lift.Seed S.board where
  F := base
  K := K
  α := W.σ
  β := W.β
  ι := κ
  V := V
  d := order ν B S.J
  x := focus
  M _ := Amp.lift B
  ev := W.ev
  u := W.u
  β_mem := W.mem
  decks := W.decks
  card_ι := W.card
  card_Mon := W.cardMon
  d_le := W.bound
  x_le := W.focus_le
  M_le := W.bound_lift
  ev_indep := W.indep
  u_light := W.light
  law := W.law
lemma kit_exists (H : Witness G x y) (lc : LightCoordination) (hv : V.Ready False)
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (L : LensAt (V.sys pr) A focus)
    (σ : Scale) (β : qbar) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ σ.S)
    (hx : x = translate z (A.P.val.map σ.ι))
    (a : ℂ) (ha : a ∈ σ.S) (hy : y = a * σ.ι (Complex.exp β)) :
    ∃ (K : IntermediateField ℚ ℂ) (r : ℕ → ℕ), NumberField K ∧
      (∀ f, Grows f → Grows (fun s => r (f s))) ∧
      ∀ S : H.Schedule, r S.J ≤ S.b → Nonempty (Kit V focus L.B K S) := by
  obtain ⟨T, hT, hTs, h⟩ := samples_of_lens σ L
  obtain ⟨K, F, hK, hm, hunc, hF, hl⟩ := lc σ β (insert a (T ∪ Set.range z))
    ((hT.union (Set.finite_range _)).insert _) (by
      rintro _ (rfl|ht|⟨_, rfl⟩)
      exacts [ha, hTs _ ht, hz _])
  obtain ⟨c, hc, hs⟩ := h F (fun _ ht => hF _ (.inr (.inl ht)))
  have hz' (i) : z i ∈ F := hF _ (.inr (.inr ⟨i, rfl⟩))
  have ha' : a ∈ F := hF _ (.inl rfl)
  obtain ⟨d, _, hd⟩ := hv 1
  obtain ⟨C, hC⟩ := lift_bound ν L.B
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i => (focus i).natAbs)).bddAbove
  let o := order ν L.B
  refine ⟨K, fun J => max (max (max d (Nat.card κ)) (Fintype.card (Mon κ (o J))))
    (max (o J) (max D (J*C))), hK, ?_, ?_⟩
  · intro f hf
    have ho : Grows (fun s => o (f s)) := hf.mul (.const _)
    exact .max' (.max' (.const _) (ho.cardMon κ)) (ho.max' (.max' (.const _) (hf.mul (.const _))))
  intro S hb
  simp only [sup_le_iff] at hb
  obtain ⟨⟨⟨hd', hk'⟩, hn⟩, ho', hD', hC'⟩ := hb
  obtain ⟨t, ht, he⟩ := H.exists_ev S.J S.N hunc
  choose u hu hu' using fun i k => H.response_law (J := S.J) hs z hz' hx hy ha' ht i (S.time_le i k)
  refine ⟨⟨σ, β, hm, ⟨d, hd', hd⟩, hk', ?_, ho', ?_, ?_, _, u,
    linearIndependent_scale he (pow_ne_zero S.J hc),
    fun i k j n => hl _ (hu i k j n), hu'⟩⟩
  · rwa [Nat.card_eq_fintype_card]
  · exact fun _ => (hD (Set.mem_range_self _)).trans hD'
  · intro i j a n
    exact (hC j a n).trans (Real.exp_le_exp.mpr (by exact_mod_cast hC'))
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- Exponential.Kummer.Group
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Kummer
open Groups Matrix
variable {R S : Type} [CommRing R] [CommRing S]
public def entry (a : Rˣ) (b : R) : GL (Fin 2) R where
  val := !![a.val, b; 0, 1]
  inv := !![(a⁻¹ : Rˣ), -((a⁻¹ : Rˣ).val * b); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
@[simp] theorem entry_val (a : Rˣ) (b : R) :
    (entry a b).val = !![a.val, b; 0, 1] := rfl
@[simp] theorem entry_one_zero : entry (1 : Rˣ) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
theorem entry_mul (a c : Rˣ) (b d : R) :
    entry a b * entry c d = entry (a * c) (a * d + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
theorem entry_inv (a : Rˣ) (b : R) :
    (entry a b)⁻¹ = entry a⁻¹ (-((a⁻¹ : Rˣ).val * b)) := Units.ext rfl
theorem map_entry (a : Rˣ) (b : R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (entry a b) = entry (Units.map σ a) (σ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
variable {X : Type} [Preaffine X]
theorem regular_entry {a : X → ℂˣ} {b : X → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => entry (a x) (b x)) := by
  rw [regular_units_iff]
  constructor
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_val, Fin.isValue, of_apply, cons_val_zero,
      Fin.zero_eta, cons_val_one, Fin.mk_one] <;> first | exact ha.units_val | exact hb | exact regular_const
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_inv, entry_val, Fin.isValue, of_apply,
      cons_val_zero, Fin.zero_eta, cons_val_one, Fin.mk_one] <;> first | exact (regular_units_inv.comp ha) | exact ((regular_units_inv.comp ha).mul hb).neg | exact regular_const
variable {ι : Type} [Fintype ι] [DecidableEq ι]
public abbrev Rows (ι : Type) := Σ _ : ι, Fin 2
public def point (a : Rˣ) (b : ι → R) : GL (Rows ι) R :=
  glBlock (fun i => entry a (b i))
@[simp] theorem point_one_zero : point (1 : Rˣ) (0 : ι → R) = 1 := by
  unfold point
  simp
  exact map_one (glBlock (d := fun _ : ι => Fin 2) (R := R))
theorem point_mul (a c : Rˣ) (b d : ι → R) :
    point a b * point c d = point (a * c) (a.val • d + b) := by
  unfold point
  rw [← map_mul]
  exact congrArg glBlock (funext fun _ => entry_mul ..)
theorem point_inv (a : Rˣ) (b : ι → R) :
    (point a b)⁻¹ = point a⁻¹ (-((a⁻¹ : Rˣ).val • b)) := by
  unfold point
  rw [← map_inv]
  exact congrArg glBlock (funext fun _ => entry_inv ..)
@[simp] theorem point_apply (a : Rˣ) (b : ι → R) (i : ι) (j k : Fin 2) :
    (point a b).val ⟨i,j⟩ ⟨i,k⟩ = !![a.val,b i;0,1] j k :=
  by simp [point]
theorem map_point (a : Rˣ) (b : ι → R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (point a b) = point (Units.map σ a) (σ ∘ b) := by
  simp [point, map_glBlock, map_entry]
theorem regular_point {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => point (a x) (b x)) :=
  regular_glBlock.comp (regular_pi fun i => regular_entry ha ((regular_apply i).comp hb))
variable (ι) in
public def group : Subgroup (GL (Rows ι) ℂ) where
  carrier := Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2)
  one_mem' := ⟨(1,0), point_one_zero⟩
  mul_mem' := by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨(_,_), (point_mul ..).symm⟩
  inv_mem' := by rintro _ ⟨_,rfl⟩; exact ⟨(_,_), (point_inv ..).symm⟩
theorem point_mem (a : ℂˣ) (b : ι → ℂ) : point a b ∈ group ι :=
  ⟨(a,b),rfl⟩
public def elt (a : ℂˣ) (b : ι → ℂ) : group ι :=
  ⟨point a b, point_mem ..⟩
section
variable (ι)
theorem group_range :
    (group ι : Set (GL (Rows ι) ℂ)) = Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2) := rfl
theorem group_closed : ZClosed (group ι : Set (GL (Rows ι) ℂ)) := by
  apply ZConstructible.zClosed_subgroup
  rw [group_range]
  exact Regular.zConstructible_range (regular_point regular_fst regular_snd)
theorem group_irreducible : ZIrreducible (group ι : Set (GL (Rows ι) ℂ)) := by
  rw [group_range, ← Set.image_univ, ← Set.univ_prod_univ]
  exact (zIrreducible_univ_units.prod zIrreducible_univ_pi_complex).image (regular_point regular_fst regular_snd)
theorem group_connected : ZConnected (group ι : Set (GL (Rows ι) ℂ)) :=
  (group_irreducible _).zConnected
theorem group_definedOver : DefinedOver ℚ (group ι : Set (GL (Rows ι) ℂ)) := by
  intro σ _
  rintro _ ⟨⟨a,b⟩, rfl⟩
  change GeneralLinearGroup.map σ.toRingHom (point a b) ∈ group ι
  rw [map_point]
  exact point_mem ..
end
@[simp] theorem elt_one_zero : elt 1 (0 : ι → ℂ) = 1 := Subtype.ext point_one_zero
theorem elt_mul (a c : ℂˣ) (b d : ι → ℂ) :
    elt a b * elt c d = elt (a * c) (a.val • d + b) := Subtype.ext (point_mul ..)
theorem regular_elt {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => elt (a x) (b x)) :=
  (regular_point ha hb).subtype_mk _
theorem char_eq (χ : group ι →* ℂˣ) (h : Regular χ) :
    ∃ m : ℤ, ∀ a b, χ (elt a b) = a ^ m := by
  have hd : Regular (fun a => χ (elt a 0)) :=
    h.comp (regular_elt regular_id' regular_const)
  obtain ⟨m,hm⟩ := hd.exists_zpow_units (by simp)
  refine ⟨m, fun a b => ?_⟩
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  have eq : elt u 0 * elt 1 b = elt 1 b * (elt 1 b * elt u 0) := by
    simp [elt_mul, u, two_smul ℂ]
  have hb : χ (elt 1 b) = 1 := by
    have := congrArg χ eq.symm
    rw [map_mul, map_mul, map_mul, mul_comm _ (χ _)] at this
    exact mul_right_cancel (this.trans (one_mul _).symm)
  rw [show elt a b = elt 1 b * elt a 0 by simp [elt_mul], map_mul, hb, one_mul, hm]
end OAI.NumberTheory.Transcendence.Exponential.Kummer
end
end

-- Groups.RSys.Sub
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
open Module (finrank)
variable (S : Submodule ℂ (n → ℂ)) (T : Submodule ℂ (m → ℂ))
variable (f : Matrix m n ℂ)
lemma dRSub_eq_glSub : X.dRSub S = glSub X.P S := rfl
lemma dRSub_injective : Injective X.dRSub := (glSub X.P).injective
lemma finrank_dRSub : finrank ℂ (X.dRSub S) = finrank ℂ S :=
  finrank_glSub X.P S
lemma P_mem_dRSub (v : n → ℂ) :
    X.P.val *ᵥ v ∈ X.dRSub S ↔ v ∈ S :=
  gl_mem_glSub X.P S
lemma dRSub_map :
    Y.dRSub (S.map f.mulVecLin) = (X.dRSub S).map (X.dR Y f).mulVecLin :=
  msq_glSub_map (X.dR_comm Y f) S
lemma dRSub_comap :
    X.dRSub (T.comap f.mulVecLin) = (Y.dRSub T).comap (X.dR Y f).mulVecLin :=
  msq_glSub_comap (X.dR_comm Y f) T
lemma dRSub_range : Y.dRSub f.mulVecLin.range = (X.dR Y f).mulVecLin.range :=
  msq_glSub_range (X.dR_comm Y f)
lemma dRSub_ker : X.dRSub f.mulVecLin.ker = (X.dR Y f).mulVecLin.ker :=
  msq_glSub_ker (X.dR_comm Y f)
lemma dRSub_dotPerp : X.dual.dRSub (dotPerp S) = dotPerp (X.dRSub S) :=
  (dotPerp_glSub _ _).symm
lemma twistSub_dRSub (σ : GalC) :
    twistSub σ (X.dRSub S) = X.dRSub (glSub (X.jump σ) (twistSub σ S)) := by
  rw [dRSub_eq_glSub, twistSub_glSub, ← P_mul_jump, glSub_mul, dRSub_eq_glSub]
variable {X Y Z W S T f}
lemma definedOver_dRSub_iff (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (X.dRSub S)) ↔
      ∀ σ, Fixes σ K → MatStable (X.jump σ).val S := by
  rw [definedOver_iff_twistSub]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [twistSub_dRSub, h.twistSub_eq hσ, X.dRSub_injective.eq_iff, matStable_iff_glSub]
lemma IsSub.stable_jump (hs : X.IsSub S) {σ : GalC} (hσ : Fixes σ K) :
    MatStable (X.jump σ).val S :=
  (definedOver_dRSub_iff (hs.defined.of_rat K)).mp hs.defined_dR σ hσ
lemma IsSub.stable_gen (hs : X.IsSub S) (i : Gen K I) :
    MatStable (X.gen i).val S := by
  cases i with
  | inl i => exact hs.stable i
  | inr σ => exact hs.stable_jump σ.property
lemma isSub_iff_gen :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ i, MatStable (X.gen i).val S :=
  ⟨fun h => ⟨h.defined, h.stable_gen⟩,
    fun ⟨hd, h⟩ =>
      ⟨hd, (definedOver_dRSub_iff (hd.of_rat K)).mpr (fun σ hσ => h (.inr ⟨σ, hσ⟩)),
        fun i => h (.inl i)⟩⟩
lemma IsSub.of_gen {U : RSys L J n} (h : U.IsSub S)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j) : X.IsSub S := by
  refine isSub_iff_gen.mpr ⟨h.defined, fun i => ?_⟩
  obtain ⟨j, hj⟩ := h' i
  rw [hj]
  exact h.stable_gen j
lemma IsSub.of_reads {U : RSys L J n} (h : U.IsSub S)
    {r : Gen K I → J} (hX : Reads r U X) : X.IsSub S :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm⟩
lemma isSub_top (X : RSys K I n) : X.IsSub ⊤ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_top, fun _ => matStable_top⟩
lemma isSub_bot (X : RSys K I n) : X.IsSub ⊥ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_bot, fun _ => matStable_bot⟩
namespace IsSub
lemma sup {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊔ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_sup h'.defined,
    fun j => (h.stable_gen j).sup (h'.stable_gen j)⟩
lemma iSup {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨆ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iSup fun i => (h i).defined,
    fun j => MatStable.iSup fun i => (h i).stable_gen j⟩
lemma inf {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊓ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_inf h'.defined,
    fun j => (h.stable_gen j).inf (h'.stable_gen j)⟩
lemma iInf {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨅ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iInf fun i => (h i).defined,
    fun j => MatStable.iInf fun i => (h i).stable_gen j⟩
lemma map (h : X.IsSub S) (hf : X.IsHom Y f) :
    Y.IsSub (S.map f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_map hf.rat,
    fun i => (h.stable_gen i).map (hf.gen_comm i)⟩
lemma comap (h : Y.IsSub T) (hf : X.IsHom Y f) :
    X.IsSub (T.comap f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_comap hf.rat,
    fun i => (h.stable_gen i).comap (hf.gen_comm i)⟩
lemma dual (h : X.IsSub S) : X.dual.IsSub (dotPerp S) := by
  refine isSub_iff_gen.mpr ⟨h.defined.dotPerp, fun i => ?_⟩
  rw [dual_gen]
  exact (h.stable_gen i).dotPerp_dual
end IsSub
lemma isSub_dual_iff : X.dual.IsSub (dotPerp S) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, IsSub.dual⟩
  rw [← dotPerp_dotPerp S]
  exact h.dual
lemma IsHom.range (hf : X.IsHom Y f) : Y.IsSub f.mulVecLin.range := by
  rw [← Submodule.map_top]
  exact X.isSub_top.map hf
lemma IsHom.ker (hf : X.IsHom Y f) : X.IsSub f.mulVecLin.ker := by
  rw [← Submodule.comap_bot]
  exact Y.isSub_bot.comap hf
lemma IsHom.isSub_map_iff (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    Y.IsSub (S.map f.mulVecLin) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  rw [← Submodule.comap_map_eq_of_injective (f := f.mulVecLin) hi S]
  exact h.comap hf
lemma IsHom.isSub_comap_iff (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    X.IsSub (T.comap f.mulVecLin) ↔ Y.IsSub T := by
  refine ⟨fun h => ?_, fun h => h.comap hf⟩
  rw [← Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs T]
  exact h.map hf
lemma exists_mono_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hi : Injective f.mulVec) (hi' : Injective d.mulVec)
    (hd : Y.dRSub f.mulVecLin.range = d.mulVecLin.range)
    (h : ∀ i, MatStable (Y.T i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_range (b := Y.P) hi hi' hd
  choose T hT using fun i => (h i).lift_gl hi
  let X : RSys K I n := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨X, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
lemma exists_epi_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hs : Surjective f.mulVec) (hs' : Surjective d.mulVec)
    (hd : X.dRSub f.mulVecLin.ker = d.mulVecLin.ker)
    (h : ∀ i, MatStable (X.T i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_ker (a := X.P) hs hs' hd
  choose T hT using fun i => (h i).desc_gl hs
  let Y : RSys K I m := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨Y, ⟨hr, he.symm ▸ hr', hT⟩, he⟩
namespace IsSub
lemma exists_domain (h : Y.IsSub f.mulVecLin.range)
    (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec) :
    ∃ X : RSys K I n, X.IsHom Y f := by
  have hd : finrank ℂ (Y.dRSub f.mulVecLin.range) = Fintype.card n :=
    (Y.finrank_dRSub _).trans ((injective_mulVec_iff_rank f).mp hi)
  obtain ⟨d, hr', hi', he⟩ := h.defined_dR.exists_minj_range hd
  obtain ⟨X, hX, _⟩ := exists_mono_dR hr hr' hi hi' he.symm h.stable
  exact ⟨X, hX⟩
lemma exists_codomain (h : X.IsSub f.mulVecLin.ker)
    (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec) :
    ∃ Y : RSys K I m, X.IsHom Y f := by
  have h' := h.dual
  rw [dotPerp_ker] at h'
  obtain ⟨Y, hY⟩ := h'.exists_domain hr.transpose (minj_transpose.mpr hs)
  exact ⟨Y.dual, hY.dual⟩
lemma exists_mono_of_card (h : X.IsSub S) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (Y : RSys K I m) (i : Matrix n m ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S := by
  obtain ⟨i, hr, hi, rfl⟩ := h.defined.exists_minj_range hd
  obtain ⟨Y, hY⟩ := h.exists_domain hr hi
  exact ⟨Y, i, hY, hi, rfl⟩
lemma exists_epi_of_card (h : X.IsSub S) (hd : finrank ℂ (dotPerp S) = Fintype.card m) :
    ∃ (Y : RSys K I m) (p : Matrix m n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S := by
  obtain ⟨p, hr, hs, rfl⟩ := h.defined.exists_msurj_ker hd
  obtain ⟨Y, hY⟩ := h.exists_codomain hr hs
  exact ⟨Y, p, hY, hs, rfl⟩
lemma exists_mono (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (i : Matrix n u ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S :=
  ⟨.of _, h.exists_mono_of_card (Fintype.card_fin _).symm⟩
lemma exists_epi (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (p : Matrix u n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S :=
  ⟨.of _, h.exists_epi_of_card (Fintype.card_fin _).symm⟩
end IsSub
lemma exists_mono_gen (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec)
    (h : ∀ i, MatStable (Y.gen i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_range, h⟩).exists_domain hr hi
lemma exists_epi_gen (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec)
    (h : ∀ i, MatStable (X.gen i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_ker, h⟩).exists_codomain hr hs
lemma IsHom.exists_kernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ Exact i.mulVec f.mulVec := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.ker.exists_mono
  exact ⟨u, V, i, hi, hi', mat_exact_iff.mpr he.symm⟩
lemma IsHom.exists_cokernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u m ℂ),
      Y.IsHom V p ∧ Surjective p.mulVec ∧ Exact f.mulVec p.mulVec := by
  obtain ⟨u, V, p, hp, hp', he⟩ := hf.range.exists_epi
  exact ⟨u, V, p, hp, hp', mat_exact_iff.mpr he⟩
lemma IsHom.exists_factor (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u n ℂ) (i : Matrix m u ℂ),
      X.IsHom V p ∧ Surjective p.mulVec ∧ V.IsHom Y i ∧ Injective i.mulVec ∧ i * p = f := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.range.exists_mono
  obtain ⟨p, hp, rfl⟩ := hi.lift hi' hf he.ge
  refine ⟨u, V, p, i, hp, ?_, hi, hi', rfl⟩
  intro v
  obtain ⟨w, hw⟩ := he.le (show i *ᵥ v ∈ i.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi' ((mulVec_mulVec ..).trans hw)⟩
variable {i : Matrix n m ℂ} {q : Matrix l m ℂ}
lemma exists_roof
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : X.IsSub i.mulVecLin.range)
    (h2 : X.IsSub (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q := by
  obtain ⟨Y, hY⟩ := h1.exists_domain hir hi
  obtain ⟨Z, hZ⟩ := ((hY.isSub_map_iff hi).mp h2).exists_codomain hqr hq
  exact ⟨Y, Z, hY, hZ⟩
lemma exists_roof_gen
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ j, MatStable (X.gen j).val i.mulVecLin.range)
    (h2 : ∀ j, MatStable (X.gen j).val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof hir hi hqr hq
    (isSub_iff_gen.mpr ⟨hir.definedOver_range, h1⟩)
    (isSub_iff_gen.mpr ⟨hqr.definedOver_ker.mat_map hir, h2⟩)
lemma exists_roof_group
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ g ∈ X.group, MatStable g.val i.mulVecLin.range)
    (h2 : ∀ g ∈ X.group, MatStable g.val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof_gen hir hi hqr hq (fun j => h1 _ (X.gen_mem_group j)) (fun j => h2 _ (X.gen_mem_group j))
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- MixedTate.TMatrix.Reindex
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix
open Matrix Groups
variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]
variable (p : TMatrix n) (e : n ≃ m)
public def reindex : TMatrix m where
  deg i := p.deg (e.symm i)
  P := glReindex e p.P
  triangular i j h := by simpa using p.triangular _ _ h
@[simp] theorem reindex_deg (i) : (p.reindex e).deg i = p.deg (e.symm i) := rfl
theorem reindex_P : (p.reindex e).P = glReindex e p.P := rfl
theorem reindex_apply (i j) :
    (p.reindex e).P i j = p.P (e.symm i) (e.symm j) := rfl
@[simp] theorem reindex_refl : p.reindex (.refl _) = p := rfl
theorem reindex_trans (f : m ≃ k) : p.reindex (e.trans f) = (p.reindex e).reindex f := rfl
@[simp] theorem reindex_symm : (p.reindex e).reindex e.symm = p := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]
theorem grade_reindex (x : ℂˣ) :
    gradeUnit (p.reindex e).deg x = glReindex e (gradeUnit p.deg x) := by
  apply Units.ext
  rw [glReindex_val, gradeUnit_val, gradeUnit_val]
  ext
  simp [diagonal_apply]
theorem reindex_toSys : (p.reindex e).toSys = p.toSys.reindex e := by
  refine RSys.ext rfl (funext fun t => ?_)
  rw [RSys.reindex_T, toSys_T, toSys_T, reindex_P, grade_reindex, map_mul, map_mul, map_inv _ p.P]
end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
end
end

-- Exponential.Displacement.Contradiction
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Groups Drive Arith Probe Lens PolyAction Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℂ)}
variable {base K : IntermediateField ℚ ℂ}
namespace Witness
variable {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
variable {x : Coord ι ν → ℂ} {y : ℂ} {H : Witness G x y} {S : H.Schedule}
section
variable {Γ : Type} [Group Γ] {p : Nat.Primes}
variable {pt : H.Key S.J → Coord ι ν → ZMod p}
private def spot (ρ : Γ →* GL ι (ZMod p)) (σ : Γ) (z : Coord ι ν → ZMod p) :=
  translate z (ρ σ⁻¹).val
omit [Fintype ν] [DecidableEq ν] in
private lemma spot_one (ρ : Γ →* GL ι (ZMod p)) : spot (ν := ν) ρ 1 = id := by
  funext z
  simp [spot]
private def packet (hp : H.Sample pt) (ρ : Γ →* GL ι (ZMod p)) (i : Fin H.e) :
    S.board.Packet p Γ where
  F := H.chiSet S.J S.N
  d σ j := pointRow S.J (spot ρ σ (pt j)) H.topLane
  b σ j := pointRow S.J (spot ρ σ (pt j)) (H.oblique (pt j) i)
  surj_A k r := H.surj_pullA hp (S.time_le none k) r
  surj_B k r := by
    have hl (a : Fin (2*H.e)) : S.time none k + 1 + a.val ≤ S.N := by
      rw [← S.time_some]; exact S.time_le _ _
    obtain ⟨u, hu⟩ := H.surj_pullB hp hl r
    exact ⟨u, fun a => by
      specialize hu a
      rw [← S.time_some] at hu
      exact hu⟩
  zero_B _ v hv _ := H.pullB_zero v hv
  fill_A k r := by
    rw [spot_one]
    exact H.reachable_fill hp (S.time_le none k) r
  absorbed_A k j := by
    rw [spot_one]
    exact H.reachable_oblique S.J (hp.good j) (S.time_le none k) i
end
variable {V : Vertex base κ} {pr : Set Nat.Primes}
variable {A : RSys qbar (↥pr × ↥(GK base)) ι} {focus : κ → ℤ}
variable [NumberField base] [NumberField K]
private lemma admits (L : LensAt (V.sys pr) A focus)
    (W : Kit V focus L.B K S)
    (F : IntermediateField ℚ ℂ) (hF : GK F ≤ GK base)
    (p : Nat.Primes) (C : ℕ) (hd : (L.denom : ZMod p) ≠ 0)
    (hJ : S.J < Nat.card (ZMod p)) (hb : S.b < Nat.card (ZMod p))
    (ρ : GK F →* GL ι (ZMod p))
    (hs : ∀ σ, ∃ c : (ZMod p)ˣ,
      Sends L.B (V.galMod p (Subgroup.inclusion hF σ)) (ρ σ) c)
    (hp : H.Passes F C S.J ρ) :
    Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  constructor
  · obtain ⟨hf, _⟩ := L.focus_cast hd
    exact ⟨Units.mk0 _ (pow_ne_zero S.J hf.d), fun _ j => Amp.active _ hJ hf j⟩
  obtain ⟨pt, i, hp, ho⟩ := hp
  refine ⟨packet hp ρ i, H.card_chiSet, ?_, ?_⟩
  · intro j
    apply (ho j).mono le_rfl
    rintro σ ⟨hσ, h⟩
    obtain ⟨_, hg, he⟩ := H.good_of_success i h
    obtain ⟨a, ha⟩ := H.reachable_shift S.J S.N i hg he
    exact ⟨hσ, a, fun k => ha _ (S.time_le none k)⟩
  · intro σ
    obtain ⟨c, hc⟩ := hs σ⁻¹
    rw [_root_.map_inv (Subgroup.inclusion hF), _root_.map_inv (V.galMod p)] at hc
    have horder := W.bound.trans_lt hb
    have hr (v : H.Lane none → ZMod p) (z : Coord ι ν → ZMod p) :
        W.make.Rel (Subgroup.inclusion hF σ) (c ^ S.J) none
          (pointRow S.J (spot ρ 1 z) v) (pointRow S.J (spot ρ σ z) v) := by
      rw [spot_one]
      intro j
      exact Amp.shift _ horder hc j z v
    exact ⟨_, fun j => ⟨hr H.topLane (pt j), hr (H.oblique (pt j) i) (pt j)⟩⟩
private lemma threshold {α : Type} (f : α → ℕ) {P : α → Prop} (h : ∀ᶠ t in cofinite, P t) :
    ∃ n, ∀ t, n < f t → P t := by
  obtain ⟨n, hn⟩ := ((eventually_cofinite.mp h).image f).bddAbove
  exact ⟨n, fun t ht => by_contradiction fun h => ht.not_ge (hn ⟨t, h, rfl⟩)⟩
private lemma prepare (H : Witness G x y) (K F : IntermediateField ℚ ℂ)
    [NumberField K] [NumberField F]
    (hF : GK F ≤ GK base) (hv : Continuous V.gal)
    (L : LensAt (V.sys pr) A focus)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : Motion G pr (fun t : ↥pr × ↥(GK F) => A.T (t.1, Subgroup.inclusion hF t.2))) :
    ∃ (E : IntermediateField ℚ ℂ) (D d m : ℕ), NumberField E ∧
      ∀ (S : H.Schedule) (W : Kit V focus L.B K S) (C : ℕ), D ≤ C →
      ∀ p : Nat.Primes, m < p.val → (E →+* ℚ_[p]) → S.b < p.val → d + S.J < p.val →
        Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  obtain ⟨f, d, D, hf, h⟩ := H.motion_test F
  obtain ⟨E₁, _, h₁⟩ := hpr
  obtain ⟨E₂, _, h₂⟩ := hm f hf
  obtain ⟨m₁, hm₁⟩ := threshold (fun p : Nat.Primes => p.val) h₁
  obtain ⟨m₂, hm₂⟩ := threshold (fun p : pr => p.val.val) h₂
  refine ⟨E₁ ⊔ E₂, D, d, max (max m₁ m₂) L.denom.natAbs, inferInstance, ?_⟩
  intro S W C hC p hp ep hb hJ
  simp only [max_lt_iff] at hp
  have hpr := hm₁ p hp.1.1 (ep.comp (IntermediateField.inclusion le_sup_left).toRingHom)
  obtain ⟨σ, g, hg, hu⟩ := hm₂ ⟨p, hpr⟩ hp.1.2
    (ep.comp (IntermediateField.inclusion le_sup_right).toRingHom)
  have hd : (L.denom : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun e => hp.2.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero e L.denom_ne_zero)
  obtain ⟨ρ, hl, hs, hr⟩ := L.residual hv p hpr hd
  rw [← Nat.card_zmod p.val] at hb hJ
  refine admits L W F hF p C hd (lt_of_le_of_lt (Nat.le_add_left ..) hJ) hb
    (ρ.comp (Subgroup.inclusion hF)) (fun _ => hs _) ?_
  refine h (ρ.comp (Subgroup.inclusion hF)) (hl.comp_continuous
    (show Continuous (Subgroup.inclusion hF) from continuous_subtype_val.subtype_mk _))
    ⟨σ, ?_⟩ C S.J hC hJ
  rw [MonoidHom.comp_apply]
  exact hr (Subgroup.inclusion hF σ) g hg f hu
end Witness
theorem cancels_of_extracted (np : NoPacket) (lc : Witness.LightCoordination)
    [NumberField base]
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (he : Extracted base pr False A)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : base ≤ F),
      Motion G pr (fun t : ↥pr × ↥(GK F) =>
        A.T (t.1, Subgroup.inclusion (GK_antitone hF) t.2))) :
    Cancels G A.P := by
  intro scale M hM ν _ z hz β a ha x y hx hy H
  let : DecidableEq ν := Classical.typeDecidableEq ν
  have hx' : x = translate (glueCoords M.val z) (A.P.val.map scale.ι) := hx
  have hz' : ∀ i, glueCoords M.val z i ∈ scale.S := by
    rintro (⟨i,j⟩|i)
    exacts [hM i j, hz i]
  obtain ⟨κ, V, hv, hv', focus, L⟩ := he
  let lens := L.some
  obtain ⟨K, r, hK, hr, kw⟩ := H.kit_exists lc hv lens scale β _ hz' hx' a ha hy
  let F := base ⊔ K
  have ge : base ≤ F := le_sup_left
  obtain ⟨E, D, d, m, hE, admitPkt⟩ := H.prepare K F (GK_antitone ge) hv' lens hpr (hm F ge)
  obtain ⟨C, hC, build⟩ := H.exists_schedule D (fun J => max (r J) (max m (d + J)))
    (fun _ h => (hr _ h).max' (.max' (.const _) (.add (.const _) h)))
  apply np E C
  filter_upwards [build] with s h no
  obtain ⟨S, hs, model, hbudget, hsmall⟩ := h
  simp only [sup_le_iff] at hbudget
  obtain ⟨W⟩ := kw S hbudget.1
  refine no S.board hs _ _ _ model W.make (GK F) (GK_antitone ge)
    (GK_antitone (show K ≤ F from le_sup_right)) ?_
  intro p hp ep
  have hb : S.b < p.val := by
    have : Real.exp s ≤ (p.val : ℝ) := by
      rw [← Real.exp_log (show (0:ℝ) < p.val from Nat.cast_pos.mpr p.2.pos)]
      exact Real.exp_le_exp.mpr hp.1
    exact_mod_cast hsmall.trans_le this
  exact admitPkt S W C hC p (hbudget.2.1.trans_lt hb) ep hb (hbudget.2.2.trans_lt hb)
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- Curves.Integrals.Pole
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Topology Filter unitInterval
variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}
namespace HasPathDerivAt
variable {F : PathFn x ℂ} {ω : (ℂ → C) → ℂ → ℂ}
theorem chain {γ : πpath x y} (h : HasPathDerivAt F γ ω)
    {f : ℂ → ℂ} {d} (hf : HasDerivAt f d (F γ)) :
    HasPathDerivAt (fun _ δ => f (F δ)) γ (fun p z => d * ω p z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, hg.comp f, ?_⟩
  rintro p t rfl hp
  exact (hg.self.symm ▸ hf : HasDerivAt f d (g (p t))).comp t (h rfl hp)
theorem branch_continuousAt [IsAnalyticCurve C] {T : Type*} [TopologicalSpace T]
    {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
    (h : HasPathDerivAt F (q t) ω) (hp : ContinuousAt p t) (hq : BranchAt p q t) :
    ContinuousAt (fun u => F (q u)) t := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (p t)
  have : ContinuousAt g (p t) := by
    refine ((h (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
      (e.continuousAt he)).congr ?_
    filter_upwards [e.eventually_left_inv he] with _ h
    exact congrArg g h
  exact (this.comp hp).congr (EventuallyEq.symm (hg.branch hq))
end HasPathDerivAt
@[simp] theorem iteratedIntegral_cast (γ : πpath x y)
    {x' y' : C} (hx : x' = x) (hy : y' = y) (l) :
    iteratedIntegral (γ.cast hx hy) l = iteratedIntegral γ l := by
  subst_vars
  simp
namespace OneForm
public def dlog (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0) : OneForm C :=
  mul _ (fun z => (hf z).inv (hne z)) (d f hf)
variable (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0)
theorem dlog_eval {p : ℂ → C} {t} (hp : HolAt p t) :
    (dlog f hf hne).eval p t = deriv (f ∘ p) t / f (p t) := by
  rw [dlog, mul_eval, d_eval _ _ hp, div_eq_inv_mul]
variable [IsAnalyticCurve C]
theorem exp_dlog (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [dlog f hf hne]) = f y / f x := by
  have : Complex.exp (-iteratedIntegral γ [dlog f hf hne]) * f y = f x := by
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, .const ..⟩
    refine (((single_deriv ..).chain ((hasDerivAt_id' _).neg.cexp)).mul
      (pathDeriv_of_hol f hf _)).congr ?_
    rintro p t rfl hp
    rw [dlog, mul_eval]
    field_simp [hne]
    simp
  rw [eq_div_iff (hne x), ← this, Complex.exp_neg]
  simp
theorem integral_dlog (p : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) = f (p t) / f (p 0)) :
    iteratedIntegral (.mk p) [dlog f hf hne] = l 1 - l 0 := by
  let g (t) := iteratedIntegral (.mk (p.subpath 0 t)) [dlog f hf hne] - (l t - l 0)
  have hg : Continuous g :=
    Continuous.sub (continuous_iff_continuousAt.mpr (fun t => (single_deriv ..).branch_continuousAt
      (p.continuous.continuousAt) (branchAt_subpath p 0 t))) (hl.sub continuous_const)
  have h : Set.range g ⊆ Set.range (fun n : ℤ => n * tatePeriod) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g t) = 1 from
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [exp_dlog, he]))
    exact ⟨n, hn.symm⟩
  have eq : g 1 = g 0 :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ h (isPreconnected_range hg)
      (Set.mem_range_self _) (Set.mem_range_self _)
  simpa [g, sub_eq_zero] using eq
end OneForm
theorem single_conjugate [IsAnalyticCurve C] (γ : πpath x y) (δ : πpath y y) (ω) :
    iteratedIntegral ((γ.trans δ).trans γ.symm) [ω] = iteratedIntegral δ [ω] := by
  rw [single_trans, single_trans, add_comm (iteratedIntegral γ _),
    add_assoc, ← single_trans]
  simp
section
variable {α : Type} (p : α ↪ ℂ)
theorem poleForm_eq_dlog (i : α) :
    poleForm p i =
      OneForm.dlog (fun z : poleDomain p => (z : ℂ) - p i)
        (fun _ => regAt_subtype_val.sub regAt_const)
        (fun z => sub_ne_zero.mpr (ne_pole p z i)) := by
  apply OneForm.ext; intro f t hf
  rw [OneForm.dlog_eval _ _ _ hf, poleForm_eval _ _ hf]
  simp only [Function.comp_def, deriv_sub_const]
variable [Finite α] {x y : poleDomain p}
theorem exp_single_pole (i) (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [poleForm p i]) =
      ((y : ℂ) - p i) / ((x : ℂ) - p i) := by
  rw [poleForm_eq_dlog, OneForm.exp_dlog]
theorem single_pole_log (i) (γ : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) =
      ((γ t : ℂ) - p i) / ((γ 0 : ℂ) - p i)) :
    iteratedIntegral (.mk γ) [poleForm p i] = l 1 - l 0 := by
  rw [poleForm_eq_dlog]
  exact OneForm.integral_dlog _ _ _ _ _ hl he
theorem single_pole_small (i) (γ : Path x x) (a : ℂ)
    (h : ∀ t, ‖(γ t : ℂ) - a‖ < ‖a - p i‖) :
    iteratedIntegral (.mk γ) [poleForm p i] = 0 := by
  have ha : 0 < ‖a - p i‖ := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have h' := norm_pos_iff.mp ha
  let f (z : poleDomain p) := ((z : ℂ) - p i)/(a - p i)
  have hf (z) : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_pole p z i)) h'
  rw [single_pole_log p i γ (fun t => Complex.log (f (γ t)))]
  · simp
  · refine (show Continuous (f ∘ γ) by unfold f; fun_prop).clog (fun t => ?_)
    have : ‖f (γ t) - 1‖ < 1 := by
      rw [show f (γ t) - 1 = ((γ t : ℂ) - a)/(a - p i) by unfold f; field_simp; ring]
      rw [norm_div]
      exact (div_lt_one ha).mpr (h t)
    exact Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; exact this)
  · intro t
    rw [Complex.exp_sub, Complex.exp_log (hf _), Complex.exp_log (hf _)]
    exact div_div_div_cancel_right₀ h' _ _
variable [DecidableEq α]
theorem PositiveAround.single_pole (i j : α) (γ : πpath x x)
    (h : PositiveAround (p j) γ) :
    iteratedIntegral γ [poleForm p i] = if i = j then tatePeriod else 0 := by
  split
  · subst j
    obtain ⟨u, y, a, q, hu, -, hq, rfl⟩ := h 1 one_pos
    rw [single_conjugate, single_pole_log p _ _ (fun t => tatePeriod * (t : ℝ)) (by fun_prop)]
    · simp
    intro t
    rw [hq, hq]
    simp [tatePeriod, mul_div_cancel_left₀ _ hu]
  · rename_i ne
    obtain ⟨u, y, a, q, -, hu, hq, rfl⟩ :=
      h ‖p j - p i‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (p.injective.ne (Ne.symm ne))))
    rw [single_conjugate]
    apply single_pole_small _ _ _ (p j)
    intro t
    simpa [hq, Complex.norm_exp] using hu
theorem exists_normal_pole_basis [FreeLine] :
    ∃ b : PathBasis (poleDomain p) α, ∀ (x) (i j : α),
      iteratedIntegral (b.gen x j) [poleForm p i] = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := FreeLine.positive (poleDomain p) p rfl
  exact ⟨b, fun x i j => PositiveAround.single_pole p _ _ _ (h x j)⟩
open MixedTate Matrix Series
theorem exists_adjusted_matrix [FreeLine] (x y : poleDomain p)
    {n : ℕ} (L R : TWords ℂ α n) (hL : aug L = 1) (hR : aug R = 1) :
    ∃ P : TMatrix (Word α n), IsWordMatrix (Submodule.span ℚ
      (Set.range (fun γ : πpath x y => L * poleHolonomy p (.fin n) γ * R))) P := by
  obtain ⟨b, hb⟩ := exists_normal_pole_basis p
  let B := b.comparison n (poleForm p) x y
  let F : TWords ℂ α n →ₗ[ℂ] TWords ℂ α n := (LinearMap.mulRight _ R).comp
    ((LinearMap.mulLeft _ L).comp B)
  have ht : TriDeg (fun w : Word α n => (w.val.length : ℤ)) tatePeriod (Series.toMatrix F) := by
    intro v w h
    dsimp only at h ⊢
    have hw : (B (W w.val)).OrderGE v.val.length :=
      b.orderGE_lift _ _ _ ((orderGE_W _).mono (by omega))
    rw [Series.toMatrix_apply]
    change (L * B (W w.val) * R) v.val = _
    rw [(hw.mul_left L).leading_mul_right, hw.leading_mul_left, hL, hR, one_mul, mul_one,
      ← Series.toMatrix_apply B v w]
    unfold B PathBasis.comparison
    rw [b.tri_lift (r := tatePeriod) _ _ _ _ _ _ (by omega), zpow_natCast]
    · split
      · subst v; rfl
      · rfl
    · intro hn i j
      change holonomy _ _ _ _ = _
      rw [holonomy_apply _ _ (show (Bound.fin n).Allows [i].length from hn)]
      exact hb x i j
  let P := TMatrix.ofMatrix _ _ ht
  refine ⟨P, fun _ => rfl, ?_⟩
  have hcol : wordColumn P = (fun w => F (W w.val)) := by
    funext w
    apply Series.coeff_injective
    funext v
    rw [coeff_eq, coeff_eq, wordColumn_coeff]
    exact Series.toMatrix_apply _ _ _
  have hpath (γ : πpath x y) :
      L * poleHolonomy p (.fin n) γ * R = F (b.betti ℂ n γ) := by
    unfold poleHolonomy
    rw [← b.comparison_betti]
    rfl
  simp_rw [hcol, hpath]
  exact (b.span_apply x y (F.restrictScalars ℚ)).symm
theorem exists_path_matrix [FreeLine] (x y : poleDomain p) (n : ℕ) :
    ∃ P, IsPathMatrix p x y n P := by
  simpa only [one_mul, mul_one] using! exists_adjusted_matrix p x y (n := n) 1 1 (map_one _) (map_one _)
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Exponential.Kummer.Motion
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Kummer
open Groups Matrix Filter PadicLogarithms Arith.Local
open MvPolynomial (aeval)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {S : Set Nat.Primes}
theorem motion (L : LogData K ι)
    (hi : ∀ e : ι → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0)
    (ρ : ↥S × ↥(GK K) → GL (Rows ι) ℂ)
    (hρ : ∀ (p : S) (σ : GK K), ∃ g : GL (Rows ι) ℤ_[p.val.val],
      GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
      GeneralLinearGroup.map PadicInt.toZMod g =
        point (modCyc _ σ) (L.kum _ σ)) :
    Motion (group ι) S ρ := by
  obtain ⟨d, hd, e, he, hopen⟩ := L.exists_gal hi
  rintro f ⟨_, ⟨⟨a,b⟩,rfl⟩, h⟩
  let z := aeval (glValues (point a b)) f
  have hz : z ≠ 0 := h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a.val he
  have hne : c ≠ 0 := by rintro rfl; exact a.ne_zero (hc.symm.trans (zero_pow he.ne'))
  let R := Algebra.adjoin ℤ (insert z⁻¹ (insert c (insert c⁻¹ (Set.range b))))
  let c' : Rˣ :=
    ⟨⟨c, Algebra.subset_adjoin (by simp)⟩, ⟨c⁻¹, Algebra.subset_adjoin (by simp)⟩,
      Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩
  let b' (i) : R := ⟨b i, Algebra.subset_adjoin (by simp)⟩
  let ψ := R.val.toRingHom
  have ha : Units.map ψ (c' ^ e) = a := by
    rw [map_pow]
    exact Units.ext hc
  have hu : IsUnit (aeval (glValues (point (c' ^ e) b')) f) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, Algebra.subset_adjoin (by simp)⟩, ?_⟩
    apply (show Function.Injective ψ from Subtype.val_injective)
    rw [map_mul, ← aeval_glValues_map_int, map_point, ha, map_one]
    exact mul_inv_cancel₀ hz
  have : Algebra.FiniteType ℤ R :=
    R.fg_iff_finiteType.mp <| Subalgebra.fg_def.mpr
      ⟨_, (((Set.finite_range b).insert _).insert _).insert _, rfl⟩
  obtain ⟨F,hF,hF'⟩ := exists_padic_specialization R
  refine ⟨F, hF, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    (hF'.and (primes_eventually_coprime hd.ne'))] with p hp j
  obtain ⟨w⟩ := hp.1 j
  let φ := PadicInt.toZMod.comp w
  obtain ⟨σ,hσ,hσ'⟩ := hopen p.val.val p.val.prop.pos
    (fun i => φ (b' i) / d) (Units.map φ c')
  have hk : L.kum _ σ = φ ∘ b' := by
    rw [hσ]
    exact funext fun i => by
      rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _
        ((ZMod.isUnit_iff_coprime _ _).mpr hp.2.symm).ne_zero]
      rfl
  obtain ⟨g,hg,hg'⟩ := hρ p σ
  refine ⟨σ,g,hg,?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    ← aeval_glValues_map_int, hg', hk, hσ', ← map_pow, ← map_point, aeval_glValues_map_int]
  exact (hu.map φ).ne_zero
end OAI.NumberTheory.Transcendence.Exponential.Kummer
end
end

-- Exponential.Kummer.Spec
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Kummer
public def Obstruction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ℓ : ι → ℂ),
    (∀ i, Complex.exp (ℓ i) ∈ qbar) →
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) →
    CharObstruction (group ι) (elt tatePeriodUnit ℓ)
end OAI.NumberTheory.Transcendence.Exponential.Kummer
end
end

-- Groups.RSys.Biprod
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
section
variable (n m R : Type*) [CommRing R] [DecidableEq n] [DecidableEq m]
public def matInl : Matrix (n ⊕ m) n R := fromRows 1 0
public def matFst : Matrix n (n ⊕ m) R := fromCols 1 0
public def matInr : Matrix (n ⊕ m) m R := fromRows 0 1
public def matSnd : Matrix m (n ⊕ m) R := fromCols 0 1
variable {n m R} {l : Type*}
section
omit [DecidableEq m]
lemma transpose_matInl : (matInl n m R)ᵀ = matFst n m R := by
  rw [matInl, transpose_fromRows, transpose_one, transpose_zero]; rfl
lemma transpose_matFst : (matFst n m R)ᵀ = matInl n m R := by
  rw [← transpose_matInl, transpose_transpose]
lemma matInl_mulVec [Fintype n] (v : n → R) :
    matInl n m R *ᵥ v = Sum.elim v 0 := by
  rw [matInl, fromRows_mulVec, one_mulVec, zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matFst_mulVec (v : n ⊕ m → R) : matFst n m R *ᵥ v = v ∘ Sum.inl := by
  simp [matFst, fromCols_mulVec]
lemma matFst_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matFst n m R * fromRows A B = A := by
  simp [matFst, fromCols_mul_fromRows]
lemma cols_mul_matInl (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInl n m R = A := by
  simp [matInl, fromCols_mul_fromRows]
end
section
omit [DecidableEq n]
lemma transpose_matInr : (matInr n m R)ᵀ = matSnd n m R := by
  rw [matInr, transpose_fromRows, transpose_one, transpose_zero]; rfl
lemma transpose_matSnd : (matSnd n m R)ᵀ = matInr n m R := by
  rw [← transpose_matInr, transpose_transpose]
lemma matInr_mulVec [Fintype m] (v : m → R) :
    matInr n m R *ᵥ v = Sum.elim (0 : n → R) v := by
  rw [matInr, fromRows_mulVec, one_mulVec, zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matSnd_mulVec (v : n ⊕ m → R) : matSnd n m R *ᵥ v = v ∘ Sum.inr := by
  simp [matSnd, fromCols_mulVec]
lemma matSnd_mul_rows (A : Matrix n l R) (B : Matrix m l R) :
    matSnd n m R * fromRows A B = B := by
  simp [matSnd, fromCols_mul_fromRows]
lemma cols_mul_matInr (A : Matrix l n R) (B : Matrix l m R) :
    fromCols A B * matInr n m R = B := by
  simp [matInr, fromCols_mul_fromRows]
end
variable [Fintype n] [Fintype m]
section
omit [DecidableEq m]
lemma matFst_mul (A : Matrix (n ⊕ m) l R) : matFst n m R * A = A.toRows₁ :=
  calc
    _ = matFst n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matFst_mul_rows ..
lemma mul_matInl (A : Matrix l (n ⊕ m) R) : A * matInl n m R = A.toCols₁ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInl n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInl ..
lemma matFst_mul_matInl : matFst n m R * matInl n m R = 1 :=
  matFst_mul_rows ..
lemma minj_matInl : Injective (matInl n m R).mulVec :=
  minj_of_leftInverse matFst_mul_matInl
lemma msurj_matFst : Surjective (matFst n m R).mulVec :=
  msurj_of_rightInverse matFst_mul_matInl
end
section
omit [DecidableEq n]
lemma matSnd_mul (A : Matrix (n ⊕ m) l R) : matSnd n m R * A = A.toRows₂ :=
  calc
    _ = matSnd n m R * fromRows A.toRows₁ A.toRows₂ := by rw [fromRows_toRows]
    _ = _ := matSnd_mul_rows ..
lemma mul_matInr (A : Matrix l (n ⊕ m) R) : A * matInr n m R = A.toCols₂ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInr n m R := by rw [fromCols_toCols]
    _ = _ := cols_mul_matInr ..
lemma matSnd_mul_matInr : matSnd n m R * matInr n m R = 1 :=
  matSnd_mul_rows ..
lemma minj_matInr : Injective (matInr n m R).mulVec :=
  minj_of_leftInverse matSnd_mul_matInr
lemma msurj_matSnd : Surjective (matSnd n m R).mulVec :=
  msurj_of_rightInverse matSnd_mul_matInr
end
lemma matFst_mul_matInr : matFst n m R * matInr n m R = 0 :=
  matFst_mul_rows ..
lemma matSnd_mul_matInl : matSnd n m R * matInl n m R = 0 :=
  matSnd_mul_rows ..
lemma mat_rows_ext {A B : Matrix (n ⊕ m) l R}
    (h : matFst n m R * A = matFst n m R * B)
    (k : matSnd n m R * A = matSnd n m R * B) : A = B := by
  rw [matFst_mul, matFst_mul] at h
  rw [matSnd_mul, matSnd_mul] at k
  rw [← fromRows_toRows A, h, k, fromRows_toRows]
lemma mat_cols_ext {A B : Matrix l (n ⊕ m) R}
    (h : A * matInl n m R = B * matInl n m R)
    (k : A * matInr n m R = B * matInr n m R) : A = B := by
  rw [mul_matInl, mul_matInl] at h
  rw [mul_matInr, mul_matInr] at k
  rw [← fromCols_toCols A, h, k, fromCols_toCols]
lemma matInl_mul_matFst_add :
    matInl n m R * matFst n m R + matInr n m R * matSnd n m R = 1 := by
  apply mat_cols_ext <;>
    simp [Matrix.add_mul, Matrix.mul_assoc, matFst_mul_matInl, matSnd_mul_matInr,
      matFst_mul_matInr, matSnd_mul_matInl]
end
section
variable {n m l p R : Type*} [CommRing R]
variable (A : Matrix l n R) (B : Matrix p m R)
section
variable [DecidableEq n] [DecidableEq l]
lemma msq_matInl [Fintype n] [Fintype m] [Fintype l] :
    matInl l p R * A = fromBlocks A 0 0 B * matInl n m R :=
  msq_fromRows (msq_id A) (msq_zero A B)
lemma msq_matFst [Fintype n] [Fintype l] [Fintype p] :
    matFst l p R * fromBlocks A 0 0 B = A * matFst n m R :=
  msq_fromCols (msq_id A) (msq_zero B A)
end
section
variable [DecidableEq m] [DecidableEq p]
lemma msq_matInr [Fintype n] [Fintype m] [Fintype p] :
    matInr l p R * B = fromBlocks A 0 0 B * matInr n m R :=
  msq_fromRows (msq_zero B A) (msq_id B)
lemma msq_matSnd [Fintype m] [Fintype l] [Fintype p] :
    matSnd l p R * fromBlocks A 0 0 B = B * matSnd n m R :=
  msq_fromCols (msq_zero A B) (msq_id B)
end
end
variable {n m R R' : Type*} [CommRing R] [CommRing R']
lemma map_matInl [DecidableEq n] (φ : R →+* R') :
    (matInl n m R).map φ = matInl n m R' := by
  simp [matInl, fromRows_map]
lemma map_matFst [DecidableEq n] (φ : R →+* R') :
    (matFst n m R).map φ = matFst n m R' := by
  simp [matFst, fromCols_map]
lemma map_matInr [DecidableEq m] (φ : R →+* R') :
    (matInr n m R).map φ = matInr n m R' := by
  simp [matInr, fromRows_map]
lemma map_matSnd [DecidableEq m] (φ : R →+* R') :
    (matSnd n m R).map φ = matSnd n m R' := by
  simp [matSnd, fromCols_map]
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
lemma dR_matInl :
    X.dR (X.sum Y) (matInl n m ℂ) = matInl n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInl X.P.val Y.P.val)
lemma dR_matFst :
    (X.sum Y).dR X (matFst n m ℂ) = matFst n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matFst X.P.val Y.P.val)
lemma isHom_matInl : X.IsHom (X.sum Y) (matInl n m ℂ) :=
  IsHom.fromRows X.isHom_id (X.isHom_zero Y)
lemma isHom_matFst : (X.sum Y).IsHom X (matFst n m ℂ) :=
  IsHom.fromCols X.isHom_id (Y.isHom_zero X)
lemma subquotient_sum_left : X.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInl Y) minj_matInl
lemma generatedBy_sum_left : X.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_left Y).generatedBy
lemma dR_matInr :
    Y.dR (X.sum Y) (matInr n m ℂ) = matInr n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInr X.P.val Y.P.val)
lemma dR_matSnd :
    (X.sum Y).dR Y (matSnd n m ℂ) = matSnd n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matSnd X.P.val Y.P.val)
lemma isHom_matInr : Y.IsHom (X.sum Y) (matInr n m ℂ) :=
  IsHom.fromRows (Y.isHom_zero X) Y.isHom_id
lemma isHom_matSnd : (X.sum Y).IsHom Y (matSnd n m ℂ) :=
  IsHom.fromCols (X.isHom_zero Y) Y.isHom_id
lemma subquotient_sum_right : Y.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInr Y) minj_matInr
lemma generatedBy_sum_right : Y.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_right Y).generatedBy
variable {X Y Z W}
lemma IsHom.toRows₁ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom X f.toRows₁ := by
  rw [← matFst_mul]
  exact (X.isHom_matFst Y).comp h
lemma IsHom.toCols₁ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    X.IsHom Z f.toCols₁ := by
  rw [← mul_matInl]
  exact h.comp (X.isHom_matInl Y)
lemma IsHom.toRows₂ {f : Matrix (n ⊕ m) l ℂ} (h : Z.IsHom (X.sum Y) f) :
    Z.IsHom Y f.toRows₂ := by
  rw [← matSnd_mul]
  exact (X.isHom_matSnd Y).comp h
lemma IsHom.toCols₂ {f : Matrix l (n ⊕ m) ℂ} (h : (X.sum Y).IsHom Z f) :
    Y.IsHom Z f.toCols₂ := by
  rw [← mul_matInr]
  exact h.comp (X.isHom_matInr Y)
lemma isHom_fromRows_iff {f : Matrix n l ℂ} {g : Matrix m l ℂ} :
    Z.IsHom (X.sum Y) (fromRows f g) ↔ Z.IsHom X f ∧ Z.IsHom Y g :=
  ⟨fun h => ⟨h.toRows₁, h.toRows₂⟩, fun h => h.1.fromRows h.2⟩
lemma isHom_fromCols_iff {f : Matrix l n ℂ} {g : Matrix l m ℂ} :
    (X.sum Y).IsHom Z (fromCols f g) ↔ X.IsHom Z f ∧ Y.IsHom Z g :=
  ⟨fun h => ⟨h.toCols₁, h.toCols₂⟩, fun h => h.1.fromCols h.2⟩
lemma isHom_fromBlocks_iff {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ} :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) ↔
      X.IsHom Z a ∧ Y.IsHom Z b ∧ X.IsHom W c ∧ Y.IsHom W d := by
  rw [← fromRows_fromCols_eq_fromBlocks, isHom_fromRows_iff, isHom_fromCols_iff,
    isHom_fromCols_iff, and_assoc]
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Curves.Integrals.Line
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential Polynomial
variable {α k : Type} [Field k] (p : α ↪ k)
public def poleMap {K : Type} [Field K] (ι : k →+* K) : α ↪ K :=
  p.trans ⟨ι, ι.injective⟩
@[simp] theorem poleMap_apply {K : Type} [Field K] (ι : k →+* K) (i) :
    poleMap p ι i = ι (p i) := rfl
variable [Finite α]
public def poleLine : Line k := .punctured (Set.finite_range p).toFinset
theorem poleLine_eval {M : Type*} [CommRing M] (ι : k →+* M) (z : M) :
    IsUnit ((poleLine p).d.eval₂ ι z) ↔ ∀ i, IsUnit (z - ι (p i)) := by
  simp [poleLine, Line.punctured, eval₂_finsetProd]
public def polePt {M : Type*} [CommRing M] (ι : k →+* M) (z : M)
    (hz : ∀ i, IsUnit (z - ι (p i))) : Sol ι (poleLine p).R :=
  (poleLine p).eval ι z ((poleLine_eval ..).mpr hz)
@[simp] theorem polePt_t {M : Type*} [CommRing M] (ι : k →+* M) (z : M) (hz) :
    polePt p ι z hz (poleLine p).t = z :=
  Line.eval_t ..
theorem isUnit_t_sub {M : Type*} [CommRing M] {ι : k →+* M}
    (x : Sol ι (poleLine p).R) (i : α) : IsUnit (x (poleLine p).t - ι (p i)) :=
  (poleLine_eval ..).mp (Line.eval_isUnit _ x) i
public def poleUnit (i : α) : (poleLine p).Rˣ :=
  (isUnit_t_sub p (ι := algebraMap k (poleLine p).R)
    ⟨RingHom.id _, fun _ => rfl⟩ i).unit
theorem poleUnit_val (i : α) :
    (poleUnit p i : (poleLine p).R) = (poleLine p).t - algebraMap _ _ (p i) := rfl
public def poleDlog (i : α) : Ω[(poleLine p).R⁄k] :=
  (poleUnit p i)⁻¹.val • D k _ (poleLine p).t
theorem poleDlog_eq (i : α) :
    poleDlog p i = ((poleUnit p i)⁻¹).val • D k _ (poleUnit p i).val := by
  simp [poleUnit_val, poleDlog]
variable (ι : k →+* ℂ)
theorem U_poleLine :
    U ((poleLine p).poles ι) = poleDomain (poleMap p ι) := by
  ext
  simp only [U, Set.mem_compl_iff, Finset.mem_coe, Line.mem_poles,
    mem_poleDomain, poleMap_apply]
  simpa only [isUnit_iff_ne_zero, sub_ne_zero] using poleLine_eval p ι _
public def poleEquiv : Sol ι (poleLine p).R ≃ₜ poleDomain (poleMap p ι) where
  toFun x := ⟨x (poleLine p).t, (mem_poleDomain ..).mpr fun i =>
    sub_ne_zero.mp (isUnit_t_sub p x i).ne_zero⟩
  invFun z := polePt p ι z (fun i => (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  left_inv _ := Line.sol_ext _ (polePt_t ..)
  right_inv _ := Subtype.ext (polePt_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := by
    have : Topology.IsOpenEmbedding (fun x : Sol ι (poleLine p).R => x (poleLine p).t) :=
      (Sol.polynomialHomeo ι).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ (poleLine p).d)
    rw [this.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : poleDomain (poleMap p ι) → ℂ)).congr
      (fun z => (polePt_t p ι z.val _).symm)
theorem poleEquiv_apply (x) :
    (poleEquiv p ι x : ℂ) = x (poleLine p).t := rfl
@[simp] theorem poleEquiv_symm_t (z) :
    (poleEquiv p ι).symm z (poleLine p).t = z :=
  congrArg Subtype.val ((poleEquiv p ι).apply_symm_apply _)
theorem hol_poleEquiv (x) : HolAt (poleEquiv p ι) x :=
  (Sol.regAt_apply _ _).subtype_mk _
theorem pathConnected_poleLine : PathConnectedSpace (Sol ι (poleLine p).R) :=
  (poleEquiv p ι).symm.surjective.pathConnectedSpace (poleEquiv p ι).symm.continuous
variable {ι}
theorem oneForm_poleDlog (i) :
    oneForm ι (poleDlog p i) =
      OneForm.pull _ (hol_poleEquiv p ι) (poleForm (poleMap p ι) i) := by
  apply OneForm.ext; intro f z hf
  have := (hol_poleEquiv p ι _).comp hf
  have hi : f z ((poleUnit p i)⁻¹).val = (f z (poleLine p).t - ι (p i))⁻¹ := by
    rw [← show f z (poleUnit p i).val = f z (poleLine p).t - ι (p i) from by simp [poleUnit_val]]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ this, div_eq_inv_mul, poleDlog,
    oneForm_eval_smul, oneForm_eval_D _ hf, hi]
  rfl
section
variable [CurveTopo]
noncomputable local instance _linst_13b8_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem poleHolonomy_map {x y : Sol ι (poleLine p).R} (γ : πpath x y) (b : Bound) :
    poleHolonomy (poleMap p ι) b (γ.map (poleEquiv p ι)) =
      regularHolonomy (poleDlog p) b γ := by
  rw [poleHolonomy, holonomy_map _ _ _ _ (hol_poleEquiv p ι)]
  unfold regularHolonomy
  congr 1
  exact funext fun _ => (oneForm_poleDlog p _).symm
theorem ordinaryRat_poleEquiv (x y : Sol ι (poleLine p).R) (n : ℕ) :
    ordinaryRat (poleMap p ι) (poleEquiv p ι x) (poleEquiv p ι y) n =
      Submodule.span ℚ (Set.range (fun γ : πpath x y =>
        regularHolonomy (poleDlog p) (.fin n) γ)) := by
  rw [ordinaryRat, ← (PathBasis.viaHomeo (poleEquiv p ι) x y).surjective.range_comp]
  simp_rw [← poleHolonomy_map]
  rfl
variable [DecidableEq α] [FreeLine] (ι)
theorem poleLine_normal :
    ∃ b : PathBasis (Sol ι (poleLine p).R) α, ∀ x i j,
      b.firstPeriod (poleDlog p) x i j = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := exists_normal_pole_basis (poleMap p ι)
  refine ⟨b.comapHomeo (poleEquiv p ι), fun x i j => ?_⟩
  have := poleHolonomy_map p ((b.comapHomeo (poleEquiv p ι)).gen x j) .top
  rw [b.map_comapHomeo_gen] at this
  rw [← h (poleEquiv p ι x)]
  replace this := congrArg (fun s => s [i]) this.symm
  have t : Bound.top.Allows [i].length := trivial
  rw [regularHolonomy_apply _ _ t, poleHolonomy, holonomy_apply _ _ t] at this
  exact this
omit [DecidableEq α] in
include ι in
theorem poleDlog_basis [Perfect] : IsFormBasis (poleDlog p) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨b, h⟩ := poleLine_normal p ι
  have := pathConnected_poleLine p ι
  obtain ⟨_, hh⟩ := b.exists_isFormBasis
  have := Module.Finite.of_basis hh.basis
  let x : Sol ι (poleLine p).R := Classical.ofNonempty
  have hi : LinearIndependent k (fun i => classOf k _ (poleDlog p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    let g := (LoopChar.eval (b.gen x j)).comp (HdR.integral x)
    have hg (i) : g (classOf k _ (poleDlog p i)) = if i = j then tatePeriod else 0 :=
      h x i j
    replace hf := congrArg g hf
    simp only [map_sum, map_smulₛₗ, hg, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hf
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hf).resolve_right tatePeriod_ne_zero)
  exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by rw [b.finrank_hdR, Nat.card_eq_fintype_card])⟩
end
theorem exists_polePt {z : poleDomain (poleMap p ι)} (hz : (z : ℂ) ∈ Set.range ι) :
    ∃ x : Sol (RingHom.id k) (poleLine p).R, poleEquiv p ι (x.map ι) = z := by
  obtain ⟨a, ha⟩ := hz
  have h (i) : IsUnit (a - p i) := by
    refine (sub_ne_zero.mpr ?_).isUnit
    rintro rfl
    exact ne_pole _ z i ha.symm
  refine ⟨polePt p (RingHom.id k) a h, Subtype.ext ?_⟩
  exact (congrArg ι (polePt_t ..)).trans ha
section
variable {p : α ↪ ℂ} {x y : poleDomain p} [CurveTopo] [IteratedComparison]
theorem ordinaryRat_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    {n : ℕ} {v : TWords ℂ α n} (hv : v ∈ ordinaryRat p x y n)
    (w : Word α n) :
    v w ∈ periodField := by
  obtain ⟨p, rfl⟩ : ∃ q : α ↪ qbar, poleMap q (algebraMap qbar ℂ) = p :=
    ⟨⟨fun i => ⟨_, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_polePt p (z := x) ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨y, rfl⟩ := exists_polePt p (z := y) ⟨⟨_, hy⟩, rfl⟩
  rw [ordinaryRat_poleEquiv] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨γ, rfl⟩ := h
    rw [regularHolonomy_apply _ _ w.2]
    exact regularWord.mem_periodField γ _ (fun a => (x a).property) (fun a => (y a).property)
  | zero => simp
  | add _ _ _ _ hv hu => rw [Series.add_apply]; exact periodField.add_mem hv hu
  | smul a _ _ hv =>
    rw [Series.smul_apply, Rat.smul_def]
    exact periodField.mul_mem (by simp) hv
theorem IsPathMatrix.period [DecidableEq α] {n P} (h : IsPathMatrix p x y n P)
    (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar) (i j) :
    P.P i j ∈ periodField := by
  rw [← wordColumn_coeff]
  exact ordinaryRat_period hp hx hy (h.column_mem j) i
theorem poleHolonomy_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    (γ : πpath x y) (l) :
    poleHolonomy p .top γ l ∈ periodField := by
  have := ordinaryRat_period hp hx hy (poleHolonomy_mem p l.length γ) ⟨l, le_rfl⟩
  simpa [poleHolonomy, holonomy_apply] using this
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Exponential.Kummer.Numerical
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Kummer Groups Arith IntermediateField Matrix Complex Set
section Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Option ι → ℂ}
private def entries (i : ι) (g : GL (Rows ι) ℂ) (j : Option ι) : ℂ :=
  j.elim (g.val ⟨i, 0⟩ ⟨i, 0⟩) (fun k => g.val ⟨k, 0⟩ ⟨k, 1⟩)
private theorem entries_point (i : ι) (a : ℂˣ) (b : ι → ℂ) (j : Option ι) :
    entries i (point a b) j = j.elim a.val b := by
  simp [entries]
private theorem entries_image (i : ι) :
    zClosure (entries i '' (group ι : Set (GL (Rows ι) ℂ))) = univ := by
  have h : ∀ _ : Option ι, Set.Infinite ({0}ᶜ : Set ℂ) := fun _ => (finite_singleton _).infinite_compl
  refine eq_univ_of_univ_subset ?_
  rw [← zClosure_pi_grid h]
  apply zClosure_mono
  intro y hy
  refine ⟨point (Units.mk0 (y none) (hy none)) (y ∘ some), point_mem .., funext fun j => ?_⟩
  rw [entries_point]
  cases j <;> rfl
variable [Nonempty ι]
private theorem finite_core (h : Obstruction)
    (ht : x none = tatePeriod) (hm : ∀ i, x i ∈ logSpace)
    (hi : LinearIndependent ℚ x) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) ∧
    (BasicExclusion → ∀ β : qbar, β ≠ 0 →
      Transcendental ↥(σ.S.adjoinSet (range (σ.ι ∘ x))) (σ.ι (exp β))) := by
  let i : ι := Classical.ofNonempty
  have hl : (fun k : Option ι => k.elim tatePeriod (x ∘ some)) = x :=
    funext (by rintro (_ | _); exact ht.symm; rfl)
  have ho := h ι (x ∘ some) (fun k => hm _) (hl.symm ▸ hi) σ σ.S le_rfl
  let g := point tatePeriodUnit (x ∘ some)
  have he : entries i g = x := (funext (entries_point i tatePeriodUnit (x ∘ some))).trans hl
  constructor
  · have he' : entries i (GeneralLinearGroup.map σ.ι.toRingHom g) = σ.ι ∘ x := by
      rw [← he]
      exact funext (by rintro (_ | _) <;> rfl)
    have hr : Regular (entries i) := regular_pi (by
      rintro (_ | k)
      · simp only [entries, Option.elim_none]
        exact (regular_apply (⟨i, 0⟩ : Rows ι)).comp ((regular_apply (⟨i, 0⟩ : Rows ι)).comp (regular_units_val (Y := Matrix (Rows ι) (Rows ι) ℂ)))
      · simp only [entries, Option.elim_some]
        exact (regular_apply (⟨k, 1⟩ : Rows ι)).comp ((regular_apply (⟨k, 0⟩ : Rows ι)).comp (regular_units_val (Y := Matrix (Rows ι) (Rows ι) ℂ))))
    have heq : EquivariantOver σ.S (entries i) := by
      intro τ _ g'
      exact funext (by rintro (_ | _) <;> rfl)
    rw [ai_iff_zClosureOver, ← he']
    exact (hr.zClosureOver_eq_image heq ho.generic).trans (entries_image i)
  · intro hexc β hβ halg
    have hmle : σ.S.adjoinSet (range (σ.ι ∘ x)) ≤ σ.S ⊔ (matrixField qbar g).map σ.ι := by
      rw [adjoinSet_eq]
      refine sup_le_sup_left (adjoin_le_iff.mpr ?_) _
      rintro _ ⟨k, rfl⟩
      refine ⟨x k, ?_, rfl⟩
      rw [← he]
      cases k with
      | none => exact matrixField_mem qbar g ⟨i, 0⟩ ⟨i, 0⟩
      | some k => exact matrixField_mem qbar g ⟨k, 0⟩ ⟨k, 1⟩
    obtain ⟨a, ha, χ, hc, _, he⟩ := ho.obstruction β (halg.mono_base hmle)
    obtain ⟨m, hm⟩ := char_eq χ hc
    rw [hm] at he
    apply hexc σ (a*β) (mul_ne_zero (by exact_mod_cast ha.ne') hβ) m
    simpa [exp_nat_mul] using he
end Finite
private theorem full_core (h : Obstruction)
    {ι : Type} [Nonempty ι] {x : Option ι → ℂ}
    (ht : x none = tatePeriod) (hi : LinearIndependent ℚ x)
    (hs : Submodule.span ℚ (range x) = logSpace) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) ∧
    (BasicExclusion → ∀ β : qbar, β ≠ 0 →
      Transcendental ↥(σ.S ⊔ logField.map σ.ι) (σ.ι (exp β))) := by
  classical
  let y := σ.ι ∘ x
  have hm (i) : x i ∈ logSpace :=
    hs ▸ Submodule.subset_span (mem_range_self _)
  have fin (t : Set (Option ι)) (hf : t.Finite) :
      AlgebraicIndependent σ.S (y ∘ (Subtype.val : t → _)) ∧
      (BasicExclusion → ∀ β : qbar, β ≠ 0 →
        Transcendental ↥(σ.S.adjoinSet (y '' t)) (σ.ι (exp β))) := by
    let a : ι := Classical.ofNonempty
    let s := insert a (some ⁻¹' t)
    let : Fintype s :=
      ((hf.preimage (Option.some_injective _).injOn).insert a).fintype
    have : Nonempty s := ⟨a, mem_insert _ _⟩
    let g : Option s → Option ι := Option.map Subtype.val
    have hg : t ⊆ range g := by
      rintro (_ | i) hi'
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, mem_insert_of_mem _ hi'⟩, rfl⟩
    obtain ⟨hi', he⟩ := finite_core h (x := x ∘ g) ht (fun i => hm _)
      (hi.comp g (Option.map_injective Subtype.val_injective)) σ
    constructor
    · choose f hf using fun i : t => hg i.prop
      have eq : g ∘ f = Subtype.val := funext hf
      rw [← eq]
      exact hi'.comp f (Function.Injective.of_comp (f := g)
        (eq.symm ▸ Subtype.val_injective))
    · intro be β hβ halg
      refine he be β hβ (halg.mono_base (adjoinSet_mono le_rfl ?_))
      change y '' t ⊆ range (y ∘ g)
      exact (range_comp y g).symm ▸ image_mono hg
  refine ⟨algebraicIndependent_of_finite_type (fun t hf => (fin t hf).1), ?_⟩
  rw [logField_eq_adjoin hs, adjoin_map, ← adjoinSet_eq, ← range_comp]
  intro be β hβ halg
  obtain ⟨t, ht'⟩ := mem_acl_adjoinSet_range.mp (mem_acl.mpr halg)
  exact (fin t t.finite_toSet).2 be β hβ (mem_acl.mp ht')
theorem LogAIScaled.assemblyStep.{u} : Obstruction → LogAIScaled.{u} := by
  intro h ι ℓ hm hi σ
  obtain ⟨_, _, x, ht, hi', hs⟩ := exists_logBasis
  let g := σ.ι.toLinearMap.restrictScalars ℚ
  exact ((full_core h ht hi' hs σ).1.of_linearIndependent
    (hi.map' g (LinearMap.ker_eq_bot.mpr σ.ι.injective)) (by
      intro i
      change g (ℓ i) ∈ Submodule.span ℚ (range (g ∘ x))
      rw [range_comp, ← Submodule.map_span, hs]
      exact ⟨_, hm i, rfl⟩))
theorem ExpOverLogScaled.assemblyStep :
    Obstruction → BasicExclusion → ExpOverLogScaled := by
  intro h be β hβ σ
  obtain ⟨_, _, _, ht, hi, hs⟩ := exists_logBasis
  exact (full_core h ht hi hs σ).2 be β hβ
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- Groups.RSys.Subquotient
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
variable {X Y Z W}
lemma exists_roof_of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ) (q : Matrix m u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ V.IsHom Y q ∧ Surjective q.mulVec ∧
        f * i = g * q ∧ i.mulVecLin.range = g.mulVecLin.range.comap f.mulVecLin := by
  obtain ⟨u, V, i, hiV, hii, he⟩ := (hg.range.comap hf).exists_mono
  have hr : (f * i).mulVecLin.range = g.mulVecLin.range := by
    rw [mat_range_mul, he, Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs]
  obtain ⟨q, hq, heq⟩ := hg.lift hi (hf.comp hiV) hr.le
  refine ⟨u, V, i, q, hiV, hii, hq, ?_, heq.symm, he⟩
  rw [← heq] at hr
  intro v
  obtain ⟨w, hw⟩ := hr.ge (show g *ᵥ v ∈ g.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi ((mulVec_mulVec ..).trans hw)⟩
namespace Subquotient
lemma of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    Y.Subquotient X := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq', _⟩ := exists_roof_of_epi_mono hf hs hg hi
  exact .of_mono_epi hi hi' hq hq'
lemma trans (h : X.Subquotient Y) (h' : Y.Subquotient Z) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  obtain ⟨_, _, _, _, ha, ha', hb, hb'⟩ := of_epi_mono hr hr' hi hi'
  exact .of_mono_epi (hj.comp ha) (minj_mul hj' ha') (hq.comp hb) (msurj_mul hq' hb')
lemma sum (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.sum Z).Subquotient (Y.sum W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.sum hj) (minj_sum hi' hj')
    (hq.sum hr) (msurj_sum hq' hr')
lemma tens (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.tens Z).Subquotient (Y.tens W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.tens hj) (minj_kronecker hi' hj')
    (hq.tens hr) (msurj_kronecker hq' hr')
lemma dual (h : X.Subquotient Y) :
    X.dual.Subquotient Y.dual := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  exact .of_epi_mono hi.dual (msurj_transpose.mpr hi') hq.dual (minj_transpose.mpr hq')
lemma eval (h : X.Subquotient Y) (e : TensorExpr) :
    (X.eval e).Subquotient (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact .refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Subquotient
lemma subquotient_dual_iff : X.dual.Subquotient Y.dual ↔ X.Subquotient Y :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma subquotient_iff_epi_mono :
    X.Subquotient Y ↔
      ∃ (u : FI) (V : RSys K I u) (f : Matrix u m ℂ) (g : Matrix u n ℂ),
        Y.IsHom V f ∧ Surjective f.mulVec ∧ X.IsHom V g ∧ Injective g.mulVec := by
  constructor
  · intro h
    obtain ⟨u, V, i, q, hi, hi', hq, hq'⟩ := h.dual
    exact ⟨u, V.dual, iᵀ, qᵀ, hi.dual, msurj_transpose.mpr hi', hq.dual,
      minj_transpose.mpr hq'⟩
  · rintro ⟨_, _, _, _, hf, hf', hg, hg'⟩
    exact .of_epi_mono hf hf' hg hg'
lemma isomorphic_reindex (X : RSys K I n) (e : n ≃ m) :
    X.Isomorphic (X.reindex e) :=
  (X.isHom_reindex e).isomorphic (mbij_basisMap e)
lemma Isomorphic.subquotient_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.Subquotient Z ↔ Y.Subquotient W :=
  ⟨fun hx => (h.symm.subquotient.trans hx).trans h'.subquotient,
    fun hy => (h.subquotient.trans hy).trans h'.symm.subquotient⟩
lemma subquotient_reindex_iff (e : n ≃ l) (d : m ≃ p) :
    (X.reindex e).Subquotient (Y.reindex d) ↔ X.Subquotient Y :=
  ((X.isomorphic_reindex e).subquotient_iff (Y.isomorphic_reindex d)).symm
lemma subquotient_iff_relation :
    X.Subquotient Y ↔
      ∃ S, (Y.sum X).IsSub S ∧
        (SetLike.coe S).InjOn (matFst m n ℂ).mulVec ∧
        S.map (matSnd m n ℂ).mulVecLin = ⊤ := by
  constructor
  · rintro ⟨_, _, i, q, hi, hi', hq, hq'⟩
    refine ⟨_, (hi.fromRows hq).range, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ he
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
        matFst_mul_rows] at he
      rw [hi' he]
    · rw [← mat_range_mul, matSnd_mul_rows, mat_range_eq_top]
      exact hq'
  · rintro ⟨S, h, h₁, h₂⟩
    obtain ⟨_, _, i, hi, hi', rfl⟩ := h.exists_mono
    rw [← mat_range_mul, mat_range_eq_top] at h₂
    refine .of_mono_epi ((Y.isHom_matFst X).comp hi) ?_ ((Y.isHom_matSnd X).comp hi) h₂
    intro v w he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact hi' (h₁ ⟨v, rfl⟩ ⟨w, rfl⟩ he)
namespace Subquotient
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.Subquotient V)
    (h' : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    X.Subquotient Y := by
  obtain ⟨S, hS, h₁, h₂⟩ := subquotient_iff_relation.mp h
  exact subquotient_iff_relation.mpr ⟨S, h' S hS, h₁, h₂⟩
lemma of_gen (h : U.Subquotient V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.Subquotient Y := by
  refine h.transfer fun S hS => hS.of_gen fun i => ?_
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, by rw [sum_gen, sum_gen, hx, hy]⟩
lemma of_reads (h : U.Subquotient V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.Subquotient Y :=
  h.transfer fun _ hS => hS.of_reads (hY.sum hX)
end Subquotient
lemma exists_homs_iff {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    (hi : Injective (fromRows i q).mulVec) :
    (∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q) ↔
      IsRationalPoint ℚ i ∧ IsRationalPoint ℚ q ∧
        (Y.sum X).IsSub (fromRows i q).mulVecLin.range := by
  constructor
  · rintro ⟨_, hi, hq⟩
    exact ⟨hi.rat, hq.rat, (hi.fromRows hq).range⟩
  · rintro ⟨ri, rq, h⟩
    obtain ⟨Z, hZ⟩ := h.exists_domain (ri.fromRows rq) hi
    exact ⟨Z, isHom_fromRows_iff.mp hZ⟩
lemma transfer_roof {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    {U : RSys L J n} {V : RSys L J m} {R : RSys L J l}
    (hi : R.IsHom V i) (hi' : Injective i.mulVec) (hq : R.IsHom U q)
    (h : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    ∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q := by
  have hm : Injective (fromRows i q).mulVec :=
    minj_of_mul (A := matFst m n ℂ) (by rwa [matFst_mul_rows])
  exact (exists_homs_iff hm).mpr ⟨hi.rat, hq.rat, h _ (hi.fromRows hq).range⟩
lemma isHom_iff_graph {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ (X.sum Y).IsSub (fromRows (1 : Matrix n n ℂ) f).mulVecLin.range := by
  refine ⟨fun h => (X.isHom_id.fromRows h).range, fun h => ?_⟩
  obtain ⟨_, R, i, hi, _, he⟩ := h.exists_mono
  let g := matFst n m ℂ * i
  have hg : R.IsHom X g := (X.isHom_matFst Y).comp hi
  have hs : Surjective g.mulVec := by
    dsimp only [g]
    rw [← mat_range_eq_top, mat_range_mul, he,
      ← mat_range_mul, matFst_mul_rows, mat_range_eq_top]
    exact msurj_one
  have hf : f * g = matSnd n m ℂ * i := by
    dsimp only [g]
    obtain ⟨j, rfl⟩ := mat_range_lift he.le
    rw [← Matrix.mul_assoc (matFst n m ℂ), ← Matrix.mul_assoc (matSnd n m ℂ),
      matFst_mul_rows, matSnd_mul_rows, Matrix.one_mul]
  apply hg.cancel_right hs
  rw [hf]
  exact (X.isHom_matSnd Y).comp hi
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- Curves.GM.Basic
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Polynomial
variable (k : Type) [Field k]
public def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl
public abbrev line := poleLine (puncture k)
public abbrev R := (line k).R
public abbrev t : R k := (line k).t
@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]
theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h
public abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()
@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]
theorem ω_eq : ω k = (Ring.inverse (t k)) • KaehlerDifferential.D k (R k) (t k) := by
  unfold ω
  rw [poleDlog_eq, ← coe_poleUnit k (), Ring.inverse_unit]
local instance : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
public def laurentEquiv : R k ≃ₐ[k] LaurentPolynomial k :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _ _).restrictScalars k
@[simp] theorem laurentEquiv_t : laurentEquiv k (t k) = LaurentPolynomial.T 1 := by
  rw [laurentEquiv, AlgEquiv.restrictScalars_apply, t, Line.t, AlgEquiv.commutes,
    LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
@[simp] theorem laurentEquiv_symm_T :
    (laurentEquiv k).symm (LaurentPolynomial.T 1) = t k :=
  (laurentEquiv k).symm_apply_eq.mpr (laurentEquiv_t k).symm
variable {k}
section
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)
@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..
theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h
end
@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero
public def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one
@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..
variable {ι : k →+* ℂ} {x y : Sol ι (R k)}
open Complex
public def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])
@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)
theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H
section
variable [CurveTopo]
noncomputable local instance _linst_3d55_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl
theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]
theorem exp_regularWord (γ : πpath x y) :
    exp (regularWord γ [ω k]) = y (t k) / x (t k) := by
  rw [regularWord_ω, exp_single_pole]
  simp [poleEquiv_apply]
end
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- Exponential.PathCharacterObstruction
section
section
namespace OAI.NumberTheory.Transcendence.Exponential
open Matrix Groups Curves
public def PathCharacterObstruction : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    PathGenerated X → Sᶜ.Finite →
    ∀ G : Subgroup (GL ι ℂ), Motion G S X.T →
      ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
      DefinedOver qbar (G : Set (GL ι ℂ)) →
      TorsorCharObstruction G X.P
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- Groups.RSys.Generated
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
namespace GeneratedBy
lemma unit : (RSys.unit K I).GeneratedBy X :=
  ⟨.one, .refl _⟩
variable {X Y Z}
lemma sum (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.sum Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.plus e f, he.sum hf⟩
lemma tens (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.tens Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.tens e f, he.tens hf⟩
lemma dual (h : X.GeneratedBy Y) :
    X.dual.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨.dual e, he.dual⟩
lemma subquotient (h : Y.GeneratedBy Z) (h' : X.Subquotient Y) :
    X.GeneratedBy Z :=
  let ⟨e, he⟩ := h
  ⟨e, h'.trans he⟩
end GeneratedBy
lemma tensorClosed_principal : X.Principal.TensorClosed where
  unit := GeneratedBy.unit X
  sum _ _ _ _ _ _ _ _ := GeneratedBy.sum
  tens _ _ _ _ _ _ _ _ := GeneratedBy.tens
  dual _ _ _ _ := GeneratedBy.dual
  subquotient _ _ _ _ _ _ _ _ := GeneratedBy.subquotient
lemma principal_apply : Y.Principal X ↔ X.GeneratedBy Y := Iff.rfl
lemma principal_self : X.Principal X := GeneratedBy.refl X
lemma eval_generatedBy (e : TensorExpr) : (X.eval e).GeneratedBy X :=
  ⟨e, .refl _⟩
lemma sum_generatedBy_iff :
    (X.sum Y).GeneratedBy Z ↔ X.GeneratedBy Z ∧ Y.GeneratedBy Z :=
  ⟨fun h => ⟨h.subquotient (X.subquotient_sum_left Y),
    h.subquotient (X.subquotient_sum_right Y)⟩,
    fun h => h.1.sum h.2⟩
variable {X Y Z W} {P Q : Pred K I}
lemma GeneratedBy.trans (h : X.GeneratedBy Y) (h' : Y.GeneratedBy Z) :
    X.GeneratedBy Z :=
  Z.tensorClosed_principal.generatedBy h' h
lemma GeneratedBy.eval (h : X.GeneratedBy Y) (e : TensorExpr) :
    (X.eval e).GeneratedBy Y :=
  (X.eval_generatedBy e).trans h
lemma Pred.TensorClosed.principal_le (h : P.TensorClosed) (hX : P X) :
    X.Principal ≤ P :=
  fun _ _ _ _ hY => h.generatedBy hX hY
lemma Pred.TensorClosed.principal_le_iff (h : P.TensorClosed) :
    X.Principal ≤ P ↔ P X :=
  ⟨fun h' => h' _ _ _ X X.principal_self, h.principal_le⟩
lemma GeneratedBy.principal_le (h : X.GeneratedBy Y) :
    X.Principal ≤ Y.Principal :=
  Y.tensorClosed_principal.principal_le h
lemma principal_le_principal :
    X.Principal ≤ Y.Principal ↔ X.GeneratedBy Y :=
  Y.tensorClosed_principal.principal_le_iff
lemma principal_eq_principal :
    X.Principal = Y.Principal ↔ X.GeneratedBy Y ∧ Y.GeneratedBy X :=
  le_antisymm_iff.trans (and_congr principal_le_principal principal_le_principal)
lemma Isomorphic.generatedBy (h : X.Isomorphic Y) :
    X.GeneratedBy Y :=
  h.subquotient.generatedBy
lemma Isomorphic.principal_eq (h : X.Isomorphic Y) : X.Principal = Y.Principal :=
  principal_eq_principal.mpr ⟨h.generatedBy, h.symm.generatedBy⟩
lemma Isomorphic.generatedBy_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.GeneratedBy Z ↔ Y.GeneratedBy W := by
  simp only [← principal_le_principal, h.principal_eq, h'.principal_eq]
lemma principal_dual (X : RSys K I n) : X.dual.Principal = X.Principal :=
  principal_eq_principal.mpr
    ⟨(GeneratedBy.refl X).dual, (GeneratedBy.refl X.dual).dual⟩
lemma dual_generatedBy_iff : X.dual.GeneratedBy Y ↔ X.GeneratedBy Y :=
  ⟨fun h => h.dual, GeneratedBy.dual⟩
lemma generatedBy_dual_iff : X.GeneratedBy Y.dual ↔ X.GeneratedBy Y := by
  simp only [← principal_apply, principal_dual]
lemma principal_reindex (X : RSys K I n) (e : n ≃ m) :
    (X.reindex e).Principal = X.Principal :=
  (X.isomorphic_reindex e).symm.principal_eq
lemma GeneratedBy.reindex (h : X.GeneratedBy Y) (e : n ≃ l) :
    (X.reindex e).GeneratedBy Y :=
  h.subquotient (X.reindex_subquotient e)
namespace Pred
lemma generate_mono : Monotone (Generate (K := K) (I := I)) :=
  fun _ Q le => generate_le (le.trans (le_generate Q)) Q.tensorClosed_generate
lemma TensorClosed.generate_le_iff (h : Q.TensorClosed) :
    P.Generate ≤ Q ↔ P ≤ Q :=
  ⟨(le_generate P).trans, fun le => Pred.generate_le le h⟩
lemma TensorClosed.generate_eq (h : P.TensorClosed) : P.Generate = P :=
  le_antisymm (h.generate_le_iff.mpr le_rfl) (le_generate P)
lemma generate_generate (P : Pred K I) : P.Generate.Generate = P.Generate :=
  P.tensorClosed_generate.generate_eq
lemma generate_bot : Generate (⊥ : Pred K I) = (unit K I).Principal :=
  le_antisymm (generate_le bot_le (tensorClosed_principal _))
    ((tensorClosed_generate _).principal_le Generate.unit)
lemma apply_le (h : P ≤ Q) (hX : P X) : Q X :=
  h _ _ _ _ hX
lemma inf_iff : (P ⊓ Q) X ↔ P X ∧ Q X := Iff.rfl
lemma sup_iff : (P ⊔ Q) X ↔ P X ∨ Q X := Iff.rfl
variable {α : Sort*} (p : α → Pred K I) (X)
lemma iInf_iff : (⨅ i, p i) X ↔ ∀ i, p i X := by
  simp only [iInf_apply, iInf_Prop_eq]
lemma iSup_iff : (⨆ i, p i) X ↔ ∃ i, p i X := by
  simp only [iSup_apply, iSup_Prop_eq]
variable {X p}
lemma tensorClosed_iff_generate_le : P.TensorClosed ↔ P.Generate ≤ P :=
  ⟨fun h => h.generate_eq.le, fun h =>
    (le_antisymm h (le_generate _)) ▸ P.tensorClosed_generate⟩
lemma TensorClosed.inf (h : P.TensorClosed) (h' : Q.TensorClosed) :
    (P ⊓ Q).TensorClosed :=
  tensorClosed_iff_generate_le.mpr
    (le_inf (generate_le inf_le_left h) (generate_le inf_le_right h'))
lemma tensorClosed_iInf (h : ∀ i, (p i).TensorClosed) :
    (⨅ i, p i).TensorClosed :=
  tensorClosed_iff_generate_le.mpr (le_iInf fun i => generate_le (iInf_le p i) (h i))
lemma tensorClosed_top : TensorClosed (⊤ : Pred K I) :=
  tensorClosed_iff_generate_le.mpr le_top
lemma exists_both_of_directed (h : Directed (· ≤ ·) p)
    (hx : (⨆ i, p i) X) (hy : (⨆ i, p i) Y) :
    ∃ i, p i X ∧ p i Y := by
  obtain ⟨i, hi⟩ := (iSup_iff _ _).mp hx
  obtain ⟨j, hj⟩ := (iSup_iff _ _).mp hy
  obtain ⟨k, hik, hjk⟩ := h i j
  exact ⟨k, apply_le hik hi, apply_le hjk hj⟩
lemma tensorClosed_iSup_of_directed [Nonempty α] (h : ∀ i, (p i).TensorClosed)
    (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).TensorClosed where
  unit := (iSup_iff _ _).mpr ⟨Classical.arbitrary α, (h _).unit⟩
  sum _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).sum hx' hy')
  tens _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).tens hx' hy')
  dual _ _ _ _ hx := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).dual hx')
  subquotient _ _ _ _ _ _ _ _ hx he := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).subquotient hx' he)
lemma generate_iSup_of_directed [Nonempty α] (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).Generate = ⨆ i, (p i).Generate := by
  apply le_antisymm _ (iSup_le (fun i => generate_mono (le_iSup p i)))
  apply generate_le (iSup_mono fun i => le_generate _)
  apply tensorClosed_iSup_of_directed (fun i => tensorClosed_generate _)
  intro i j
  obtain ⟨k, hik, hjk⟩ := hd i j
  exact ⟨k, generate_mono hik, generate_mono hjk⟩
namespace TensorClosed
lemma mono (h : P.TensorClosed) (hy : P Y) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec) : P X :=
  h.subquotient hy (.of_mono hf hi)
lemma epi (h : P.TensorClosed) (hx : P X) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hs : Surjective f.mulVec) : P Y :=
  h.subquotient hx (.of_epi hf hs)
lemma iso (h : P.TensorClosed) (hx : P X) (e : X.Isomorphic Y) : P Y :=
  h.subquotient hx e.symm.subquotient
lemma iso_iff (h : P.TensorClosed) (e : X.Isomorphic Y) : P X ↔ P Y :=
  ⟨fun hx => h.iso hx e, fun hy => h.iso hy e.symm⟩
lemma dual_iff (h : P.TensorClosed) : P X.dual ↔ P X :=
  ⟨fun hx => h.dual hx, fun hx => h.dual hx⟩
lemma sum_iff (h : P.TensorClosed) : P (X.sum Y) ↔ P X ∧ P Y :=
  ⟨fun hxy => ⟨h.subquotient hxy (X.subquotient_sum_left Y),
    h.subquotient hxy (X.subquotient_sum_right Y)⟩,
    fun hxy => h.sum hxy.1 hxy.2⟩
end TensorClosed
lemma TensorClosed.of_epi (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P A → A.IsHom B f → Surjective f.mulVec → P B) :
    P.TensorClosed where
  unit := unit
  sum := sum
  tens := tens
  dual := dual
  subquotient _ _ _ _ _ _ _ _ hy h := by
    obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
    exact epi (dual (epi (dual hy) hi.dual (msurj_transpose.mpr hi'))) hq hq'
lemma TensorClosed.of_mono (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P B → A.IsHom B f → Injective f.mulVec → P A) :
    P.TensorClosed :=
  .of_epi unit sum tens dual <| by
    intro _ _ _ _ _ _ _ _ _ hx hf hs
    exact dual (mono (dual hx) hf.dual (minj_transpose.mpr hs))
end Pred
namespace GeneratedBy
variable {motive : ∀ {a : Type} [DecidableEq a] [Fintype a] (A : RSys K I a),
  A.GeneratedBy Y → Prop}
variable
    (base : motive Y (.refl _))
    (unit : motive (RSys.unit K I) (.unit _))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.sum B) (h.sum k))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.tens B) (h.tens k))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄
      (h : A.GeneratedBy Y),
      motive A h → motive A.dual h.dual)
include base unit sum tens dual
lemma induction
    (subquotient : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : B.GeneratedBy Y) (k : A.Subquotient B),
      motive B h → motive A (h.subquotient k))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  suffices aux : ∀ e : TensorExpr, motive (Y.eval e) (Y.eval_generatedBy e) by
    obtain ⟨e, he⟩ := h
    exact subquotient _ he (aux e)
  intro e
  induction e with
  | x => exact base
  | one => exact unit
  | plus _ _ ih jh => exact sum _ _ ih jh
  | tens _ _ ih jh => exact tens _ _ ih jh
  | dual _ ih => exact dual _ ih
lemma induction_epi
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : A.GeneratedBy Y) (hf : A.IsHom B f) (hs : Surjective f.mulVec),
      motive A h → motive B (h.subquotient (.of_epi hf hs)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine GeneratedBy.induction base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ h k ih
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := k
  exact epi _ hq hq' (dual _ (epi _ hi.dual (msurj_transpose.mpr hi') (dual h ih)))
lemma induction_mono
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : B.GeneratedBy Y) (hf : A.IsHom B f) (hi : Injective f.mulVec),
      motive B h → motive A (h.subquotient (.of_mono hf hi)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine induction_epi base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ _ h hf hs ih
  exact dual _ (mono _ hf.dual (minj_transpose.mpr hs) (dual h ih))
end GeneratedBy
lemma principal_sum (X : RSys K I n) (Y : RSys K I m) :
    (X.sum Y).Principal = Pred.Generate (X.Principal ⊔ Y.Principal) :=
  le_antisymm
    ((Pred.tensorClosed_generate _).principal_le (.sum
      (.of (Or.inl X.principal_self)) (.of (Or.inr Y.principal_self))))
    (Pred.generate_le
      (sup_le (X.generatedBy_sum_left Y).principal_le (X.generatedBy_sum_right Y).principal_le)
      (tensorClosed_principal _))
lemma Pred.SinglyGenerated.tensorClosed (h : P.SinglyGenerated) : P.TensorClosed := by
  obtain ⟨_, _, rfl⟩ := h
  exact tensorClosed_principal _
lemma Pred.SinglyGenerated.generate_sup (h : P.SinglyGenerated) (h' : Q.SinglyGenerated) :
    (Pred.Generate (P ⊔ Q)).SinglyGenerated := by
  obtain ⟨_, X, rfl⟩ := h
  obtain ⟨_, Y, rfl⟩ := h'
  rw [← principal_sum]
  exact singlyGenerated_principal _
namespace GeneratedBy
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.GeneratedBy V)
    (h' : ∀ e S, ((V.eval e).sum U).IsSub S → ((Y.eval e).sum X).IsSub S) :
    X.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨e, he.transfer (h' e)⟩
lemma of_gen (h : U.GeneratedBy V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.GeneratedBy Y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he.of_gen fun i => ?_⟩
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, hx, by rw [eval_gen, eval_gen, hy]⟩
lemma of_reads (h : U.GeneratedBy V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.GeneratedBy Y :=
  h.transfer fun e _ hS => hS.of_reads ((hY.eval e).sum hX)
end GeneratedBy
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- Exponential.Numerical.Descend
section
section
namespace OAI.NumberTheory.Transcendence.Exponential
open Arith
open IntermediateField
theorem LogAI.assemblyStep.{u} (h : LogAIScaled.{u}) : LogAI.{u} := by
  intro ι ℓ hℓ li
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  exact (ai_bot.mp ((h ι ℓ hℓ li σ).mono_base bot_le)).of_comp σ.ι
theorem ExpOverLog.assemblyStep (h : ExpOverLogScaled) : ExpOverLog := by
  intro β hβ hh
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  rw [← mem_acl, ← map_mem_acl σ.ι, mem_acl] at hh
  exact h β hβ σ (hh.mono_base le_sup_right)
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- Curves.GM.Cover
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
variable {k : Type} [Field k]
variable (k) in
theorem exists_root_cover [CharZero k] (n : ℕ) [NeZero n] :
    ∃ (A : Cover (line k)) (r : A), r ^ n = A.t ∧
      ∃ q : Sol (RingHom.id k) A, q r = 1 := by
  have hn : IsUnit (n : R k) := by
    rw [← map_natCast (algebraMap k (R k))]
    exact (NeZero.ne (n : k)).isUnit.map _
  let p : EtRoot (R k) := ⟨n, NeZero.ne _, t k, isUnit_t k, hn⟩
  let A := Cover.ofRing (line k) p.Alg
  refine ⟨A, p.root, p.root_pow, ?_⟩
  have hu : (1 : k) ^ p.n = (base k).toRingHom p.t := by simp [p]
  let q := p.lift (base k).toRingHom 1 hu
  refine ⟨⟨q.toRingHom, ?_⟩, p.lift_root _ _ hu⟩
  intro a
  rw [IsScalarTower.algebraMap_apply k (R k) A]
  exact (q.commutes _).trans ((base k).commutes a)
open Complex
theorem root_transport [CurveTopo] {ι : k →+* ℂ} {x y : Sol ι (R k)}
    (γ : Path x y) (n : ℕ) [NeZero n] (f : unitInterval → ℂ)
    (hc : Continuous f) (hf : ∀ s, f s ^ n = γ s (t k)) :
    f 1 = f 0 * exp (regularWord (.mk γ) [ω k] / n) := by
  have h (s) : f s ≠ 0 := by
    intro e
    exact val_ne_zero _ ((hf s).symm.trans (by rw [e, zero_pow (NeZero.ne n)]))
  obtain ⟨g,hg,-⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨_, hc.subtype_mk h⟩ (log (f 0)) (Subtype.ext (exp_log (h 0)).symm)
  have e (s) : exp (g s) = f s := congrArg Subtype.val (congrFun hg s)
  have L := single_pole_log _ () (γ.map (poleEquiv (puncture k) ι).continuous)
    (fun s => n * g s) (by fun_prop) (by
      intro s
      rw [exp_sub, exp_nat_mul, exp_nat_mul, e, e, hf, hf]
      simp [poleEquiv_apply])
  have w : regularWord (.mk γ) [ω k] = n * g 1 - n * g 0 := by
    rw [regularWord_ω]
    exact L
  rw [w, ← mul_sub, mul_div_cancel_left₀ _ (NeZero.ne _), exp_sub, e, e,
    mul_div_cancel₀ _ (h _)]
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- Curves.GM.Matrix
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Complex Matrix MixedTate
public def letter : Word Unit 1 := ⟨[()], le_rfl⟩
public def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩
@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl
theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw
theorem extSeries {A : Type*} [Zero A] {x y : TWords A Unit 1}
    (h : x letter = y letter) (g : x empty = y empty) : x = y := by
  apply Series.coeff_injective
  funext i
  rw [Series.coeff_eq, Series.coeff_eq]
  cases i using casesWord
  · exact h
  · exact g
public def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]
@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1
variable (ℓ : ℂ)
public def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv
theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]
theorem matrix_toSys : (matrix ℓ).toSys = (kummer ℓ).reindex wordEquiv :=
  TMatrix.reindex_toSys ..
theorem matrix_deg (i) : (matrix ℓ).deg i = (i.val.length : ℤ) := by
  cases i using casesWord <;> simp [matrix, TMatrix.step_deg]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
private theorem hol_eq
    (γ : πpath (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y)) (n : ℤ)
    (hn : iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()] = ℓ + n * tatePeriod) :
    poleHolonomy (poleMap (puncture k) ι) (.fin 1) γ =
      (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty := by
  apply extSeries <;>
    rw [Series.add_apply, Series.smul_apply, wordColumn_coeff, wordColumn_coeff,
      poleHolonomy, holonomy_apply _ _ (BWord.allows_length _)] <;>
    simp [hn, matrix_apply, add_comm, Rat.smul_def]
theorem isPathMatrix (h : exp ℓ = y (t k) / x (t k)) :
    IsPathMatrix (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1 (matrix ℓ) := by
  refine ⟨matrix_deg ℓ, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · let V := ordinaryRat (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1
    have hmem (n : ℤ) :
        (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty ∈ V := by
      have hn : exp (ℓ + n * tatePeriod) = y (t k) / x (t k) := by
        rw [← h, exp_add, exp_int_mul, exp_tatePeriod, _root_.one_zpow, mul_one]
      rw [← hol_eq _ _ _ (single_expPath _ hn)]
      exact poleHolonomy_mem _ _ _
    have he : wordColumn (matrix ℓ) empty ∈ V := by simpa using hmem 0
    rintro _ ⟨w,rfl⟩
    cases w using casesWord
    · simpa using V.sub_mem (hmem 1) he
    · exact he
  · rintro _ ⟨γ,rfl⟩
    have he : exp (iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()]) = exp ℓ := by
      simp [exp_single_pole, h, poleEquiv_apply]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    dsimp only [SetLike.mem_coe]
    rw [hol_eq _ _ _ hn]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
      (Submodule.subset_span ⟨_,rfl⟩)
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- Curves.Integrals.Systems
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Matrix Groups Drive
variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}
namespace PathFrame
theorem connected (F : PathFrame K A α) : ConnectedSpace (Sol (algebraMap K ℂ) A) :=
  F.b.connectedOfPt F.xc
theorem exists_frame [SmoothCurve K A] [ConnectedSpace (Sol (algebraMap K ℂ) A)]
    [FreeCurve] [Perfect] (x y : Sol (RingHom.id K) A) :
    ∃ α : Type, Finite α ∧ ∃ F : PathFrame K A α, F.x = x ∧ F.y = y := by
  obtain ⟨α, _, ⟨b⟩⟩ := FreeCurve.exists_basis A (algebraMap K ℂ)
  obtain ⟨ω, hω⟩ := b.exists_isFormBasis
  exact ⟨α, inferInstance, ⟨x, y, b, ω, hω⟩, rfl, rfl⟩
open scoped TensorProduct
open KaehlerDifferential
public def baseChange (F : PathFrame K A α) (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x := Sol.extendTensor (σ := .id L) (F.x.extend (algebraMap K L))
    y := Sol.extendTensor (σ := .id L) (F.y.extend (algebraMap K L))
    b := F.b.comapHomeo (Sol.tensorHomeomorph (σ := algebraMap L ℂ) (R := K) (A := A))
    ω := _
    basis := F.basis.tensor L }
private theorem point_eq (h : K ≤ L) (x : Sol (RingHom.id K) A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y : Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ := .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  apply Sol.ext; intro a
  change algebraMap L ℂ (Sol.extendTensor (R := K) (A := A) (σ := .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul, map_one, one_mul]
  rfl
variable [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]
theorem continuous_gal [ProGalois] (j : ℕ) : Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..
open Series
private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B : Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h : K ≤ L) (G : PathFrame L B α)
    (f : A →ₐ[K] B) (e : Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he : ∀ x a, e x a = x (f a))
    (hb : G.b = F.b.comapHomeo e) (hw : G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx : e G.xc = F.xc) (hy : e G.yc = F.yc)
    (j : ℕ) :
    G.vertex j = (F.vertex j).baseChange h := by
  apply Vertex.ext
  · rw [vertex_P, hb, hw, F.b.compGL_comapHomeo F.basis f e he, hx, hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ' := Subgroup.inclusion (GK_antitone h) τ
    have hp : G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id := by
      rw [hb, F.b.comapHomeo_push]
    have := G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f := (e : C(_, _))) he hx hy τ τ' rfl
    rw [hp, toMatrix_id, one_mul, mul_one] at this
    exact Units.ext this.symm
theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h : K ≤ L) (j : ℕ) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G : PathFrame L (L ⊗[K] A) α := F.baseChange h
  let e : Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f : A →ₐ[K] (L ⊗[K] A) := Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G, baseChange, f]
variable {B β : Type} [Finite β] [DecidableEq β] [CommRing B] [Algebra K B]
  [SmoothCurve K B] (G : PathFrame K B β)
theorem isHom_push [CurveTopo] [Perfect] [ProGalois]
    (f : B →ₐ[K] A)
    (g : C(Sol (algebraMap K ℂ) A, Sol (algebraMap K ℂ) B))
    (hg : ∀ x b, g x b = x (f b))
    (hx : g F.xc = G.xc) (hy : g F.yc = G.yc)
    (j : ℕ) (S : Set Nat.Primes) :
    (F.sys j S).IsHom (G.sys j S) (toMatrix (F.b.push ℂ j G.b g F.xc F.yc)) := by
  have P {R : Type} [CommRing R] (φ : R →+* ℂ) :
      (toMatrix (F.b.push R j G.b g F.xc F.yc)).map φ =
        toMatrix (F.b.push ℂ j G.b g F.xc F.yc) := by
    rw [toMatrix_map_iff]
    exact F.b.map_push G.b g φ _ _
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, P (algebraMap ℚ ℂ)⟩
  · obtain ⟨D, hD⟩ := F.b.compGL_push (x := F.xc) (y := F.yc) G.b F.basis G.basis j f g hg
      (fun a => ⟨F.x a, rfl⟩) (fun a => ⟨F.y a, rfl⟩)
    rw [hx, hy] at hD
    rw [RSys.dR, sys, sys, Vertex.sys_P, Vertex.sys_P,
      vertex_P, vertex_P, ← hD, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D, rfl⟩).weaken (nf_le_qbar K)
  · intro i
    let p : Nat.Primes := i.1
    letI : Fact (Nat.Prime p.val) := ⟨p.prop⟩
    let σ := (Arith.Local.stdEmbInt p.val).comp (ZHat.proj p)
    have := congrArg (fun M => M.map σ) (F.b.gal_natural j F.x F.y G.b G.x G.y f.toRingHom
      (f := g) hg hx hy i.2 i.2 rfl)
    rw [Matrix.map_mul, Matrix.map_mul, P] at this
    exact this.symm
end PathFrame
variable {X : RSys qbar (↥S × ↥(GK K)) ι}
variable [NumberField K] [CurveTopo] [Perfect]
theorem PathGenerated.matrixField_le [IteratedComparison] (h : PathGenerated X) :
    matrixField qbar X.P ≤ periodField :=
  RSys.Pred.generate_le (by
    rintro _ _ _ _ ⟨F, j⟩
    rw [matrixField_le_iff]
    exact F.b.compGL_period F.basis j (F.x.algebraic_extend _) (F.y.algebraic_extend _))
    (RSys.tensorClosed_matrixField_le periodField) _ _ _ X h
variable [ProGalois]
theorem PathGenerated.restrict [NumberField L] (p : PathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PathGenerated (sysRestrict h t X) := by
  refine RSys.Pred.Generate.restrict p le_rfl _ ?_
  rintro _ _ _ _ ⟨F, j⟩
  rw [PathFrame.sys, ← Vertex.baseChange_sys, ← PathFrame.vertex_baseChange]
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (F.baseChange h).pathGenerated _ _
theorem PathGenerated.base [NumberField L] (p : PathGenerated X) (h : K ≤ L) :
    PathGenerated (sysBase h X) :=
  p.restrict _ _
section
variable [Shrinking] [FreeCurve]
theorem PathFrame.subquotient_cover [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) :
    ∃ (D : Line K) (B : Cover D) (β : Type) (_ : Finite β) (_ : DecidableEq β)
      (G : PathFrame K B β), ∀ j S, (F.sys j S).Subquotient (G.sys j S) := by
  classical
  obtain ⟨P, hP⟩ := Shrinking.rational {F.x, F.y}
  have hx : IsUnit (F.x P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have hy : IsUnit (F.y P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have := (P.connected_iff _).mpr F.connected
  obtain ⟨β, _, G, hGx, hGy⟩ := exists_frame
    (F.x.liftAway P.B P.s hx) (F.y.liftAway P.B P.s hy)
  refine ⟨P.L, P.B, β, inferInstance, inferInstance, G, fun j S => ?_⟩
  refine .of_epi (G.isHom_push F (IsScalarTower.toAlgHom K A P.B)
    (Sol.restrictC A) (fun _ _ => rfl) ?_ ?_ j S) ?_
  · change ((G.x.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGx, Sol.restrict_liftAway]
  · change ((G.y.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGy, Sol.restrict_liftAway]
  · rintro v
    obtain ⟨w, rfl⟩ := Series.coeffEquiv.surjective v
    obtain ⟨u, rfl⟩ := G.b.push_surjective F.b _ G.xc G.yc (P.surjective_path _ _ _) w
    exact ⟨u.coeff, Series.toMatrix_mulVec ..⟩
theorem pathGenerated_le (p : RSys.Pred qbar (↥S × ↥(GK K))) (hp : p.TensorClosed)
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, p (G.sys j S)) :
    PathGenerated ≤ p := by
  apply RSys.Pred.generate_le _ hp
  rintro _ _ _ _ ⟨F, j⟩
  obtain ⟨D, B, β, _, _, G, h⟩ := F.subquotient_cover
  exact hp.subquotient (hcov ..) (h j S)
theorem PathGenerated.exists_vertex (h : PathGenerated X)
    (W : ∀ {n : Type} [DecidableEq n] [Fintype n], Vertex K n → Prop)
    (h0 : ∃ (n : FI) (V : Vertex K n), W V)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {V : Vertex K n} {U : Vertex K m}, W V → W U → W (V.sum U))
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, W (G.vertex j)) :
    ∃ (n : FI) (V : Vertex K n), W V ∧ X.GeneratedBy (V.sys S) := by
  let I := Σ n : FI, {V : Vertex K n // W V}
  let u (i : I) := (i.2.val.sys S).Principal
  have : Nonempty I := by obtain ⟨n, V, hV⟩ := h0; exact ⟨⟨n, V, hV⟩⟩
  have cl : (⨆ i, u i).TensorClosed := by
    apply RSys.Pred.tensorClosed_iSup_of_directed (fun _ => RSys.tensorClosed_principal _)
    rintro ⟨n, V, hV⟩ ⟨m, U, hU⟩
    use ⟨⟨_⟩, V.sum U, hs hV hU⟩
    change (V.sys S).Principal ≤ ((V.sum U).sys S).Principal ∧
      (U.sys S).Principal ≤ ((V.sum U).sys S).Principal
    rw [Vertex.sum_sys]
    obtain ⟨a, b⟩ := (RSys.sum_generatedBy_iff (V.sys S) (U.sys S) _).mp (.refl _)
    exact ⟨a.principal_le, b.principal_le⟩
  have cov : PathGenerated ≤ ⨆ i, u i := by
    refine pathGenerated_le _ cl ?_
    intro D B β _ _ G j
    rw [RSys.Pred.iSup_iff]
    exact ⟨⟨⟨_⟩, G.vertex j, hcov ..⟩, RSys.GeneratedBy.refl _⟩
  obtain ⟨⟨n, V, hV⟩, e⟩ := (RSys.Pred.iSup_iff _ _).mp (cov _ _ _ X h)
  exact ⟨n, V, hV, e⟩
theorem PathGenerated.exists_ready (h : PathGenerated X)
    (Q : Prop) [CoverReady Q] [Closure] (hK : Dense (K : Set ℂ)) :
    ∃ (n : FI) (V : Vertex K n),
      Continuous V.gal ∧ V.Ready Q ∧ X.GeneratedBy (V.sys S) := by
  simp only [← and_assoc]
  refine h.exists_vertex (fun V => Continuous V.gal ∧ V.Ready Q) ?_ ?_ ?_
  · exact ⟨⟨Empty⟩, Vertex.unit K _, continuous_const, Closure.empty _⟩
  · rintro n m _ _ _ _ _ _ ⟨hV, h⟩ ⟨hU, g⟩
    exact ⟨Vertex.continuous_gal_sum hV hU, h.sum g⟩
  · intro D B β _ _ G j
    exact ⟨G.continuous_gal _, CoverReady.ready hK B G _⟩
end
theorem tensorClosed_potentialPathGenerated :
    RSys.Pred.TensorClosed (PotentialPathGenerated (K := K) (S := S)) where
  unit := PathGenerated.potential .unit
  sum := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).sum (q.base le_sup_right)⟩
  tens := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).tens (q.base le_sup_right)⟩
  dual := by
    rintro _ _ _ _ ⟨L, _, h, p⟩
    exact ⟨L, inferInstance, h, p.dual⟩
  subquotient := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ g
    exact ⟨L, inferInstance, h, p.subquotient (g.restrict le_rfl _)⟩
omit [NumberField K] in
theorem PotentialPathGenerated.restrict [NumberField L] (p : PotentialPathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PotentialPathGenerated (sysRestrict h t X) := by
  obtain ⟨M, _, g, p⟩ := p
  exact ⟨L ⊔ M, inferInstance, le_sup_left, PathGenerated.restrict p le_sup_right t⟩
theorem PotentialPathGenerated.of_span (h : ∀ W : Submodule ℂ (ι → ℂ), W ≠ ⊤ →
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
      (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y ∧ Y.IsHom (sysBase h X) f ∧ ¬ f.mulVecLin.range ≤ W) :
    PotentialPathGenerated X := by
  suffices hh : ∀ W : Submodule ℂ (ι → ℂ),
      ∀ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
        (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y → Y.IsHom (sysBase h X) f → f.mulVecLin.range = W →
        PotentialPathGenerated X from
    hh _ K inferInstance le_rfl ⟨_⟩ _ 0 .unit (RSys.isHom_zero ..) rfl
  intro W
  induction W using (show WellFounded (fun a b : Submodule ℂ (ι → ℂ) => b < a) from wellFounded_gt).induction with
  | h W ih =>
    rintro M _ p n Y f hY hf rfl
    by_cases e : f.mulVecLin.range = ⊤
    · exact ⟨M, inferInstance, p, hY.subquotient (.of_epi hf (LinearMap.range_eq_top.mp e))⟩
    obtain ⟨N, _, q, m, Z, g, hZ, hg, hg'⟩ := h _ e
    let a : M ≤ M ⊔ N := le_sup_left
    let b : N ≤ M ⊔ N := le_sup_right
    have hf' : (sysBase a Y).IsHom (sysBase (p.trans a) X) f :=
      hf.restrict le_rfl _
    have hg'' : (sysBase b Z).IsHom (sysBase (p.trans a) X) g :=
      hg.restrict le_rfl _
    refine ih _ ?_ (M ⊔ N) inferInstance (p.trans a) ⟨n ⊕ m⟩
      ((sysBase a Y).sum (sysBase b Z)) (fromCols f g)
      ((hY.base a).sum (hZ.base b)) (hf'.fromCols hg'') rfl
    change f.mulVecLin.range < (fromCols f g).mulVecLin.range
    rw [lt_iff_le_not_ge]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim x 0, by simp⟩
    · intro e
      refine hg' (le_trans ?_ e)
      rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim 0 x, by simp⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Groups.RSys.ISum
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MatrixApprox
open Function (Injective Surjective Bijective)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {m n : ι → Type}
variable [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
variable [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)]
lemma twist_glBlock (σ : GalC) (x : ∀ i, GL (m i) ℂ) :
    twist σ (glBlock x) = glBlock (fun i => twist σ (x i)) :=
  map_glBlock σ.toRingHom x
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : ∀ i, RSys K I (m i)) (Y : ∀ i, RSys K I (n i))
variable {q : Type} [DecidableEq q] [Fintype q] (Z : RSys K I q)
public def iSum : RSys K I (Σ i, m i) where
  P := glBlock (fun i => (X i).P)
  T j := glBlock (fun i => (X i).T j)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.iSum_T.{_su0} : ∀ {ι : Type} [inst : DecidableEq.{1} ι] [inst_1 : Fintype.{0} ι] {m : ι → Type} [inst_2 : (i : ι) → DecidableEq.{1} (m i)] [inst_3 : (i : ι) → Fintype.{0} (m i)] {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (X : (i : ι) → OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I (m i)) (j : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.iSum.{_su0} X) j) (OAI.NumberTheory.Transcendence.Groups.glBlock.{0, 0, 0} fun i => OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (X i) j) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.iSum_P.{_su0} : ∀ {ι : Type} [inst : DecidableEq.{1} ι] [inst_1 : Fintype.{0} ι] {m : ι → Type} [inst_2 : (i : ι) → DecidableEq.{1} (m i)] [inst_3 : (i : ι) → Fintype.{0} (m i)] {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (X : (i : ι) → OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I (m i)), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.iSum.{_su0} X)) (OAI.NumberTheory.Transcendence.Groups.glBlock.{0, 0, 0} fun i => OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (X i)) := by intros; rfl
lemma iSum_jump (σ : GalC) :
    (iSum X).jump σ = glBlock (fun i => (X i).jump σ) := by
  rw [jump, iSum_P, twist_glBlock, ← map_inv, ← map_mul]
  rfl
lemma iSum_gen (j : Gen K I) :
    (iSum X).gen j = glBlock (fun i => (X i).gen j) :=
  match j with
  | .inl _ => rfl
  | .inr σ => iSum_jump X σ.val
lemma restrict_iSum (s : J → I) :
    (iSum X).restrict L s = iSum (fun i => (X i).restrict L s) := rfl
lemma Reads.iSum {X : ∀ i, RSys K I (m i)} {U : ∀ i, RSys L J (m i)} {r : Gen K I → J}
    (h : ∀ i, Reads r (U i) (X i)) :
    Reads r (iSum U) (iSum X) where
  read j := by
    rw [iSum_T, iSum_gen]
    exact congrArg _ (funext fun i => (h i).read j)
lemma isHom_blockIn (i : ι) : (X i).IsHom (iSum X) (blockIn m ℂ i) := by
  refine isHom_iff_gen.mpr ⟨isRationalPoint_basisMap _, fun _ => ?_⟩
  rw [iSum_gen, glBlock_val, blockDiagonal'_blockIn]
lemma isHom_blockOut (i : ι) : (iSum X).IsHom (X i) (blockOut m ℂ i) := by
  refine isHom_iff_gen.mpr ⟨(isRationalPoint_basisMap _).transpose, fun _ => ?_⟩
  rw [iSum_gen, glBlock_val, blockOut_blockDiagonal']
@[simp]
lemma dR_blockIn (i : ι) : (X i).dR (iSum X) (blockIn m ℂ i) = blockIn m ℂ i := by
  rw [dR_eq_iff, iSum_P, glBlock_val, blockDiagonal'_blockIn]
@[simp]
lemma dR_blockOut (i : ι) : (iSum X).dR (X i) (blockOut m ℂ i) = blockOut m ℂ i := by
  rw [dR_eq_iff, iSum_P, glBlock_val, blockOut_blockDiagonal']
lemma dR_mul_blockIn (f : Matrix q (Σ i, m i) ℂ) (i : ι) :
    (iSum X).dR Z f * blockIn m ℂ i = (X i).dR Z (f * blockIn m ℂ i) := by
  rw [dR_mul _ (iSum X), dR_blockIn]
lemma blockOut_mul_dR (f : Matrix (Σ i, m i) q ℂ) (i : ι) :
    blockOut m ℂ i * Z.dR (iSum X) f = Z.dR (X i) (blockOut m ℂ i * f) := by
  rw [dR_mul _ (iSum X), dR_blockOut]
lemma dR_blockRows (f : ∀ i, Matrix (m i) q ℂ) :
    Z.dR (iSum X) (blockRows f) = blockRows (fun i => Z.dR (X i) (f i)) :=
  blockOut_ext fun i => by rw [blockOut_mul_dR, blockOut_blockRows, blockOut_blockRows]
lemma dR_blockCols (f : ∀ i, Matrix q (m i) ℂ) :
    (iSum X).dR Z (blockCols f) = blockCols (fun i => (X i).dR Z (f i)) :=
  blockIn_ext fun i => by rw [dR_mul_blockIn, blockCols_blockIn, blockCols_blockIn]
lemma dR_blockDiagonal' (f : ∀ i, Matrix (n i) (m i) ℂ) :
    (iSum X).dR (iSum Y) (blockDiagonal' f) =
      blockDiagonal' (fun i => (X i).dR (Y i) (f i)) :=
  blockIn_ext fun i => by
    rw [dR_mul_blockIn, blockDiagonal'_blockIn, blockDiagonal'_blockIn,
      dR_mul _ (Y i), dR_blockIn]
variable {X Y Z}
lemma isHom_from_iSum_iff {f : Matrix q (Σ i, m i) ℂ} :
    (iSum X).IsHom Z f ↔ ∀ i, (X i).IsHom Z (f * blockIn m ℂ i) := by
  refine ⟨fun h i => h.comp (isHom_blockIn X i), fun h => ?_⟩
  rw [← sum_mul_blockOut f]
  exact .finsetSum fun i _ => (h i).comp (isHom_blockOut X i)
lemma isHom_to_iSum_iff {f : Matrix (Σ i, m i) q ℂ} :
    Z.IsHom (iSum X) f ↔ ∀ i, Z.IsHom (X i) (blockOut m ℂ i * f) := by
  refine ⟨fun h i => (isHom_blockOut X i).comp h, fun h => ?_⟩
  rw [← sum_blockIn_mul f]
  exact .finsetSum fun i _ => (isHom_blockIn X i).comp (h i)
lemma isHom_blockRows_iff {f : ∀ i, Matrix (m i) q ℂ} :
    Z.IsHom (iSum X) (blockRows f) ↔ ∀ i, Z.IsHom (X i) (f i) := by
  simp only [isHom_to_iSum_iff, blockOut_blockRows]
lemma isHom_blockCols_iff {f : ∀ i, Matrix q (m i) ℂ} :
    (iSum X).IsHom Z (blockCols f) ↔ ∀ i, (X i).IsHom Z (f i) := by
  simp only [isHom_from_iSum_iff, blockCols_blockIn]
lemma IsHom.iSum {f : ∀ i, Matrix (n i) (m i) ℂ}
    (h : ∀ i, (X i).IsHom (Y i) (f i)) :
    (iSum X).IsHom (iSum Y) (blockDiagonal' f) := by
  refine isHom_from_iSum_iff.mpr fun i => ?_
  rw [blockDiagonal'_blockIn]
  exact (isHom_blockIn Y i).comp (h i)
lemma Isomorphic.iSum (h : ∀ i, (X i).Isomorphic (Y i)) :
    (iSum X).Isomorphic (iSum Y) := by
  choose f hf hfb using h
  exact (IsHom.iSum hf).isomorphic (mbij_blockDiagonal' hfb)
lemma Subquotient.iSum (h : ∀ i, (X i).Subquotient (Y i)) :
    (iSum X).Subquotient (iSum Y) := by
  choose _ _ _ _ hi hi' hp hp' using h
  exact .of_mono_epi (.iSum hi) (minj_blockDiagonal' hi') (.iSum hp) (msurj_blockDiagonal' hp')
variable (X)
lemma subquotient_iSum (i : ι) :
    (X i).Subquotient (iSum X) :=
  .of_mono (isHom_blockIn X i) (minj_blockIn _ _ _)
lemma generatedBy_iSum (i : ι) :
    (X i).GeneratedBy (iSum X) :=
  (subquotient_iSum X i).generatedBy
lemma iSum_split (i : ι) :
    (iSum X).reindex (blockSplit m i) =
      (X i).sum (iSum (fun j : {j // j ≠ i} => X j)) :=
  RSys.ext (glBlock_split _ _) (funext fun _ => glBlock_split _ _)
variable {P : Pred K I} {X}
lemma Pred.iSum_of_sum
    (empty : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] [IsEmpty a]
      (A : RSys K I a), P A)
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (reindex : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ (e : a ≃ b), P A → P (A.reindex e))
    (h : ∀ i, P (X i)) : P (iSum X) := by
  induction hk : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h k ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => exact empty _
    | inr ne =>
      obtain ⟨i⟩ := ne
      rw [← reindex_reindex_symm (iSum X) (blockSplit m i)]
      apply reindex
      rw [iSum_split]
      refine sum (h i) (ih _ ?_ (fun j => h j) rfl)
      rw [← hk]
      exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
lemma Subquotient.of_isEmpty [IsEmpty q] (Z : RSys K I q)
    {p : Type} [DecidableEq p] [Fintype p] (W : RSys K I p) :
    Z.Subquotient W :=
  .of_mono (Z.isHom_zero W) (fun _ _ _ => Subsingleton.elim _ _)
lemma Pred.TensorClosed.empty [IsEmpty q] (h : P.TensorClosed) (Z : RSys K I q) : P Z :=
  h.subquotient h.unit (.of_isEmpty _ _)
lemma Pred.TensorClosed.iSum (h : P.TensorClosed) (hX : ∀ i, P (X i)) :
    P (iSum X) :=
  Pred.iSum_of_sum (fun _ _ _ _ => h.empty) h.sum
    (fun _ _ _ _ _ _ _ e ha => h.reindex ha e) hX
lemma Pred.TensorClosed.iSum_iff (h : P.TensorClosed) :
    P (RSys.iSum X) ↔ ∀ i, P (X i) :=
  ⟨fun hX i => h.subquotient hX (subquotient_iSum X i), h.iSum⟩
lemma GeneratedBy.iSum (h : ∀ i, (X i).GeneratedBy Z) :
    (iSum X).GeneratedBy Z :=
  Z.tensorClosed_principal.iSum h
lemma iSum_generatedBy_iff :
    (iSum X).GeneratedBy Z ↔ ∀ i, (X i).GeneratedBy Z :=
  Z.tensorClosed_principal.iSum_iff
lemma principal_iSum (X : ∀ i, RSys K I (m i)) :
    (iSum X).Principal = Pred.Generate (⨆ i, (X i).Principal) :=
  le_antisymm ((Pred.tensorClosed_generate _).principal_le
      ((Pred.tensorClosed_generate _).iSum
        (fun i => .of ((Pred.iSup_iff _ _).mpr ⟨i, (X i).principal_self⟩))))
    (Pred.generate_le (iSup_le fun i => (generatedBy_iSum X i).principal_le)
      (tensorClosed_principal _))
variable (K I m) in
lemma iSum_trivialSys :
    iSum (fun i => trivialSys K I (m i)) = trivialSys K I (Σ i, m i) :=
  RSys.ext (map_one glBlock) (funext fun _ => map_one glBlock)
lemma Pred.TensorClosed.trivialSys (h : P.TensorClosed)
    (q : Type) [DecidableEq q] [Fintype q] :
    P (trivialSys K I q) := by
  let e : (Σ _ : q, Unit) ≃ q := (Equiv.sigmaEquivProd _ _).trans (Equiv.prodPUnit _)
  rw [← reindex_trivialSys e, ← iSum_trivialSys]
  exact h.reindex (h.iSum (fun _ => h.unit)) e
lemma GeneratedBy.trivialSys (Z : RSys K I q)
    (p : Type) [DecidableEq p] [Fintype p] :
    (trivialSys K I p).GeneratedBy Z :=
  Z.tensorClosed_principal.trivialSys p
lemma generate_principals_iff {α : Type*} {d : α → Type}
    [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)] (A : ∀ i, RSys K I (d i)) :
    Pred.Generate (⨆ i, (A i).Principal) Z ↔
      ∃ (t : FI) (f : t → α), Z.GeneratedBy (iSum fun i => A (f i)) := by
  constructor
  · intro h
    let R := Σ t : FI, t → α
    have : Nonempty R := ⟨.of Empty, Empty.elim⟩
    let p : R → Pred K I := fun x => (iSum fun i => A (x.2 i)).Principal
    have hd : Directed (· ≤ ·) p := by
      intro x y
      let B := fun i => A (Sum.elim x.2 y.2 i)
      exact ⟨⟨.of _, Sum.elim x.2 y.2⟩,
        principal_le_principal.mpr (.iSum (fun i => generatedBy_iSum B (.inl i))),
        principal_le_principal.mpr (.iSum (fun i => generatedBy_iSum B (.inr i)))⟩
    have le0 : (⨆ i, (A i).Principal) ≤ ⨆ x, p x :=
      iSup_le fun i => le_iSup_of_le ⟨.of Unit, fun _ => i⟩
        (generatedBy_iSum (fun _ : Unit => A i) ()).principal_le
    obtain ⟨x, hx⟩ := (Pred.iSup_iff _ p).mp
      (Pred.apply_le (Pred.generate_le le0
        (Pred.tensorClosed_iSup_of_directed (fun _ => tensorClosed_principal _) hd)) h)
    exact ⟨x.1, x.2, hx⟩
  · rintro ⟨t, f, h⟩
    exact (Pred.tensorClosed_generate _).generatedBy
      ((Pred.tensorClosed_generate _).iSum
        (fun i => .of ((Pred.iSup_iff _ _).mpr ⟨f i, principal_self _⟩))) h
lemma Pred.generate_iff_iSum :
    P.Generate Z ↔
      ∃ (t : FI) (d : t → FI) (B : ∀ i, RSys K I (d i)), (∀ i, P (B i)) ∧
        Z.GeneratedBy (iSum B) := by
  constructor
  · intro h
    let α := Σ a : FI, {A : RSys K I a // P A}
    let A := fun i : α => i.2.val
    have le0 : P ≤ (⨆ i, (A i).Principal) :=
      fun _ _ _ Y hy => (Pred.iSup_iff _ _).mpr ⟨⟨.of _, Y, hy⟩, Y.principal_self⟩
    obtain ⟨t, f, hf⟩ := (generate_principals_iff A).mp (apply_le (generate_mono le0) h)
    exact ⟨t, fun i => (f i).1, fun i => A (f i), fun i => (f i).2.property, hf⟩
  · rintro ⟨t, d, B, hB, h⟩
    exact P.tensorClosed_generate.generatedBy
      (P.tensorClosed_generate.iSum (fun i => .of (hB i))) h
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- Curves.GM.Basis
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace PathBasis
theorem exists_adjusted {C α : Type*} [TopologicalSpace C] (b : PathBasis C α)
    {x y : C} (hne : x ≠ y) (γ : πpath x y) :
    ∃ c : PathBasis C α, (∀ i, c.gen x i = b.gen x i) ∧ c.refPath x y = γ := by
  classical
  let f := Function.update (b.refPath x) y γ
  have h : f x = .refl x := by simp [f, hne]
  refine ⟨.ofFundamentalGroup f (b.loops x), ?_, ?_⟩
  · intro i
    rw [ofFundamentalGroup_gen _ _ h]
    rfl
  · rw [ofFundamentalGroup_refPath, h]
    simp [f]
end PathBasis
namespace GM
open Matrix Complex
theorem sumWord {M : Type*} [AddCommMonoid M] (f : Word Unit 1 → M) :
    ∑ i, f i = f letter + f empty := by
  rw [← wordEquiv.sum_comp, Fin.sum_univ_two, wordEquiv_zero, wordEquiv_one]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
public abbrev forms (k : Type) [Field k] := poleDlog (puncture k)
public def Aligned (b : PathBasis (Sol ι (R k)) Unit) (x y : Sol ι (R k)) (ℓ : ℂ) : Prop :=
  b.compGL (forms k) 1 x y = (matrix ℓ).P
variable [CurveTopo] [Perfect] [FreeLine] {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}
theorem aligned_of
    (h : regularWord (b.gen x ()) [ω k] = tatePeriod)
    (g : regularWord (b.refPath x y) [ω k] = ℓ) :
    Aligned b x y ℓ := by
  have B := poleDlog_basis (puncture k) ι
  apply Units.ext
  ext i j
  rw [matrix_apply]
  cases i using casesWord <;> cases j using casesWord
  · rw [b.compGL_leading B _ _ _ _ _ rfl, wordEquiv_symm_letter]
    change (b.firstPeriod (poleDlog (puncture k)) x () ()) * 1 = tatePeriod
    rw [mul_one]
    exact h
  · have H := congrFun (b.compGL_betti B _ (b.refPath x y)) letter
    rw [regularHolonomy_coeff, b.betti_refPath, Matrix.mulVec, dotProduct, sumWord] at H
    simp [Series.coeff_eq] at H
    simp
    exact H.trans g
  · rw [b.compGL_triangular B _ _ _ _ _ (by decide)]
    simp
  · rw [b.compGL_leading B _ _ _ _ _ rfl]
    rfl
theorem exists_aligned (h : exp ℓ = y (t k) / x (t k)) (he : x = y → ℓ = 0) :
    ∃ b, Aligned b x y ℓ := by
  obtain ⟨b, hb⟩ := poleLine_normal (puncture k) ι
  have hg : regularWord (b.gen x ()) [ω k] = tatePeriod :=
    (hb x () ()).trans (if_pos rfl)
  by_cases hne : x = y
  · subst y
    have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve
    exact ⟨b, aligned_of hg (by simp [regularWord, he rfl])⟩
  · obtain ⟨c, hc, hr⟩ := b.exists_adjusted hne (.mk (expPath ℓ h))
    exact ⟨c, aligned_of (by rw [hc, hg]) (by rw [hr, regularWord_expPath])⟩
theorem Aligned.log_eq (h : Aligned b x y ℓ) (γ : πpath x y) :
    regularWord γ [ω k] = tatePeriod * (b.betti ℤ 1 γ [()] : ℂ) + ℓ := by
  have H := congrFun (b.compGL_betti (poleDlog_basis (puncture k) ι) _ γ) letter
  rw [h, regularHolonomy_coeff, Matrix.mulVec, dotProduct, sumWord, Series.coeff_eq,
    Series.coeff_eq] at H
  simp [matrix_apply] at H
  rw [← b.map_betti (Int.castRingHom ℂ)] at H
  simpa [-PathBasis.map_betti] using H.symm
end GM
end OAI.NumberTheory.Transcendence.Curves
end
end

-- Exponential.Displacement.Path
section
namespace OAI.NumberTheory.Transcendence
open Groups Matrix Curves Drive Arith Filter
variable {K : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
variable {ι : Type} [DecidableEq ι] [Fintype ι]
lemma Curves.PathGenerated.T_mul {X : RSys qbar (↥S × ↥(GK K)) ι}
    (h : PathGenerated X) (p : S) (g g' : GK K) :
    X.T (p, g*g') = X.T (p,g) * X.T (p,g') := by
  induction h with
  | of h =>
    cases h with
    | sys F j => exact map_mul ((F.vertex j).galC p) g g'
  | unit => exact (one_mul _).symm
  | sum _ _ ih ij =>
    rw [RSys.sum_T, ih, ij]
    exact map_mul glSum (_,_) (_,_)
  | tens _ _ ih ij =>
    rw [RSys.tens_T, ih, ij]
    exact map_mul glTens (_,_) (_,_)
  | dual _ ih =>
    rw [RSys.dual_T, ih]
    exact map_mul glDual _ _
  | subquotient _ e ih => exact e.T_mul ih
namespace Exponential
open Lens Displacement
open IntermediateField in
private lemma extend (K : IntermediateField ℚ ℂ) [NumberField K] (β : qbar) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ (β : ℂ) ∈ L := by
  have : FiniteDimensional ℚ ℚ⟮(β:ℂ)⟯ := adjoin.finiteDimensional β.property
  have : NumberField ℚ⟮(β:ℂ)⟯ := NumberField.of_module_finite ℚ _
  exact ⟨K ⊔ ℚ⟮(β:ℂ)⟯, inferInstance, le_sup_left,
    (show ℚ⟮(β:ℂ)⟯ ≤ _ from le_sup_right) (mem_adjoin_simple_self ℚ _)⟩
private lemma dense_extension (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Dense (L : Set ℂ) := by
  obtain ⟨L,hL,h,hi⟩ := extend K ⟨Complex.I, Complex.isIntegral_rat_I⟩
  refine ⟨L,hL,h,fun z => ?_⟩
  let C := L.toSubfield.topologicalClosure
  have hr (x : ℝ) : (x:ℂ) ∈ C := by
    refine Rat.denseRange_cast.induction_on x ?_ ?_
    · exact L.toSubfield.isClosed_topologicalClosure.preimage Complex.continuous_ofReal
    · intro q
      rw [Complex.ofReal_ratCast]
      exact L.toSubfield.le_topologicalClosure (L.algebraMap_mem q)
  change z ∈ C
  rw [← Complex.re_add_im z]
  exact C.add_mem (hr _) (C.mul_mem (hr _) (L.toSubfield.le_topologicalClosure hi))
private lemma coordination : Witness.LightCoordination := by
  intro σ β T hf ht
  obtain ⟨K,hK,h⟩ := Scale.finite_over hf ht
  obtain ⟨L,hL,ge,hb⟩ := extend K β
  refine ⟨L,σ.Sover L,hL,hb, ?_, fun t hm => σ.Sover_mono ge (h t hm),
    fun _ he => Scale.mem_Sover.mp he⟩
  exact not_countable (α := σ.Sover L)
theorem PathCharacterObstruction.assemblyStep
    [CurveTopo] [Perfect] [ProGalois] [Shrinking] [FreeCurve]
    [Closure] [CoverReadyQual]
    (ct : CancelToChar) (np : Probe.NoPacket) :
    PathCharacterObstruction := by
  intro K _ S ι _ _ X hx hs G hm hz hc hd
  refine ct _ _ hz hc hd ?_
  obtain ⟨L,hL,e,hl⟩ := dense_extension K
  have he : Extracted L S False (sysBase e X) := by
    refine pathGenerated_le _ (extracted_tensorClosed ..) ?_ _ _ _ _ (hx.base e)
    intro D B β _ _ F j
    exact extracted_sys (CoverReady.ready hl B F j) (F.continuous_gal j) _
  change Cancels G (sysBase e X).P
  refine cancels_of_extracted np coordination he ⟨K, inferInstance, ?_⟩ ?_
  · exact (eventually_cofinite.mpr hs).mono fun _ h _ => h
  · intro F _ ef
    have : (Subgroup.inclusion (GK_antitone (e.trans ef))).range.FiniteIndex := by
      rw [Subgroup.inclusion_range]
      infer_instance
    exact hm.restrict_finiteIndex hc hx.T_mul
      (Subgroup.inclusion (GK_antitone (e.trans ef)))
end Exponential
end OAI.NumberTheory.Transcendence
end

-- Curves.GM.Galois
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Matrix Complex PadicLogarithms
variable [CurveTopo] [Perfect] [FreeLine]
section
variable {k : Type} [Field k] {ι : k →+* ℂ}
  {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}
theorem transport_map
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    {x y : Sol ι B} (h : Aligned b (B.proj ι x) (B.proj ι y) ℓ)
    (p : ProPath x y) :
    y r = x r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 (p.map (B.proj ι)) [()]) : ℂ)) := by
  induction p using ProPath.induction with
  | closed =>
    refine isClosed_eq continuous_const <| continuous_const.mul (continuous_const.mul ?_)
    exact (continuous_of_discreteTopology
      (f := fun a => (tateChar n a : ℂ))).comp ((Series.continuous_get [()]).comp (b.continuous_proBetti.comp (ProPath.continuous_map (B.proj ι))))
  | of p =>
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have H := root_transport (γ.map (B.proj ι).continuous) n
        (fun s => γ s r) ((Sol.continuous_apply _).comp γ.continuous) (fun s => by
          rw [← map_pow, hr]; rfl)
      rw [γ.target, γ.source, h.log_eq] at H
      rw [H, ProPath.map_of, b.proBetti_of,
        ← b.map_betti (Int.castRingHom (ZMod n)), Series.map_apply,
        Int.coe_castRingHom, coe_tateChar_intCast, ← exp_add]
      rw [add_div, add_comm]
      rfl
theorem Aligned.transport {x y : Sol ι (R k)} (h : Aligned b x y ℓ)
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    (p : ProPath x y) (u : B.Fiber x) :
    B.tr p u r = u r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) := by
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  have hu : Aligned b (B.proj ι (B.point u)) (B.proj ι (B.point (B.tr p u))) ℓ := by
    simpa [B.proj_point]
  have e := transport_map B n r hr hu q
  rw [hq, b.proBetti_cast] at e
  exact e
omit [CurveTopo] [Perfect] [FreeLine] in
theorem exists_finEt [CharZero k] (ι : k →+* ℂ) (n : ℕ) [NeZero n] :
    ∃ (B : FinEt k (R k)) (r : B), r ^ n = algebraMap (R k) B (t k) ∧
      ∃ u : B.Fiber ((base k).extend ι), u r = 1 := by
  obtain ⟨A, r, hr, q, hq⟩ := exists_root_cover k n
  let B : FinEt k (R k) := {carrier := A}
  refine ⟨B, r, hr, B.fiberEquiv _ ⟨q.extend ι, ?_⟩, ?_⟩
  · apply ext ι
    change ι (q A.t) = _
    simp [← hr, hq]
  · change ι (q r) = 1
    simp [hq]
theorem Aligned.conj_transport [CharZero k] {y : Sol ι (R k)}
    (h : Aligned b ((base k).extend ι) y ℓ)
    {p p' : ProPath ((base k).extend ι) y} {σ : Gal(ℂ/ℚ)} (hp : ProPath.GalRel σ p p')
    (n : ℕ) [NeZero n] :
    σ (exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) =
      exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p' [()]) : ℂ) := by
  obtain ⟨B, r, hr, u, hu⟩ := exists_finEt ι n
  have e := hp.tr B (Sol.Conj.conj σ hp.source u) r
  erw [h.transport B n r hr, h.transport B n r hr, Sol.conj_apply, hu, map_one,
    one_mul, one_mul] at e
  exact e
end
variable [ProGalois] {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type*}
    (L : LogData K ι) (i : ι)
variable {y : Sol (RingHom.id K) (R K)}
    {b : PathBasis (Sol (algebraMap K ℂ) (R K)) Unit}
    (h : Aligned b ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (L.ell i))
include h in
theorem proBetti_gal (n : ℕ) [NeZero n] (σ : GK K)
    (p : ProPath ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    b.proBetti (ZMod n) 1 (ProPath.galK (base K) y σ p) [()] =
      (modCyc n σ).val * b.proBetti (ZMod n) 1 p [()] + L.kum n σ i := by
  have e := h.conj_transport (ProPath.galK_rel (base K) y σ p (galRes_liftGQ _)) n
  rw [← L.coe_root, map_mul, liftGQ_apply, liftGQ_apply, L.gal_root,
    gal_tateChar] at e
  apply injective_tateChar
  refine mul_left_cancel₀ (L.root_ne_zero n i) ?_
  rw [add_comm, AddChar.map_add_eq_mul, ← mul_assoc]
  exact Subtype.ext e.symm
include h in
theorem gal_matrix (n : ℕ) [NeZero n] (σ : GK K) :
    (GeneralLinearGroup.map (ZHat.mod n) (b.gal 1 (base K) y σ)).val =
      Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  apply b.matrix_ext_pro ((base K).extend _) (y.extend _)
  intro p
  rw [b.map_gal_proBetti _ _ _ (ZHat.continuous_mod _)]
  funext w
  rw [mulVec, dotProduct, sumWord]
  have H (q : ProPath ((base K).extend _) (y.extend _)) : b.proBetti (ZMod n) 1 q [] = 1 :=
    b.aug_proBetti (R := ZMod n) (n := 1) q
  cases w using casesWord <;> simp [Series.coeff_eq, proBetti_gal L i h, H]
theorem exists_frame (h : L.alpha i = 1 → L.ell i = 0) :
    ∃ F : PathFrame K (R K) Unit,
      F.x = base K ∧ F.yc (t K) = L.alpha i ∧ F.ω = forms K ∧
      (F.vertex 1).P = (matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : GK K),
        (GeneralLinearGroup.map (ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  let j := algebraMap K ℂ
  let x := base K
  let z : K := ⟨_, L.mem i⟩
  have hz : z ≠ 0 :=
    fun e => L.alpha_ne_zero i (Subtype.ext (congrArg j e))
  let y := pt (RingHom.id K) z hz.isUnit
  have hx : x.extend j (t K) = 1 := by simp [x]
  have hy : y.extend j (t K) = L.alpha i := by simp [y, j, z]
  obtain ⟨b, hb⟩ := exists_aligned (x := x.extend j) (y := y.extend j)
    (ℓ := L.ell i) (by rw [L.exp_ell, hx, hy, div_one])
    (fun e => h (Subtype.ext (by rw [← hy, ← e, hx]; rfl)))
  exact ⟨⟨x, y, b, forms K, poleDlog_basis (puncture K) j⟩, rfl, hy, rfl, hb, gal_matrix L i hb⟩
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- Exponential.Kummer.PathSystem
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Kummer
open Matrix Groups Curves Drive PadicLogarithms Arith.Local
variable [CurveTopo] [Perfect] [FreeLine] [ProGalois]
variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
theorem exists_sys_single (L : LogData K ι) (i : ι) (h : L.alpha i ≠ 1)
    (S : Set Nat.Primes) :
    ∃ X : RSys qbar (↥S × ↥(GK K)) (Fin 2), PathGenerated X ∧
      X.P = entry tatePeriodUnit (L.ell i) ∧
      ∀ (p : S) (σ : GK K), ∃ g : GL (Fin 2) ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) g = X.T (p, σ) ∧
        GeneralLinearGroup.map PadicInt.toZMod g = entry (modCyc _ σ) (L.kum _ σ i) := by
  obtain ⟨F, -, -, -, hP, hT⟩ := GM.exists_frame L i (fun h' => (h h').elim)
  let V := (F.vertex 1).reindex GM.wordEquiv.symm
  refine ⟨V.sys S, (tensorClosed_pathGenerated _ _).reindex (F.pathGenerated _ _) _, ?_, ?_⟩
  · apply Units.ext
    ext a b
    simp [V, hP, GM.matrix_apply]
  · intro p σ
    refine ⟨GeneralLinearGroup.map (ZHat.proj p.val) (V.gal σ), rfl, ?_⟩
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
      ZHat.eq_mod _ (PadicInt.toZMod.comp (ZHat.proj p.val))]
    unfold V
    rw [Vertex.reindex_gal, map_glReindex]
    apply Units.ext
    rw [glReindex_val, hT, entry_val]
    simp
theorem exists_sys [Fintype ι] [DecidableEq ι] (L : LogData K ι)
    (h : LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod L.ell))
    (S : Set Nat.Primes) :
    ∃ X : RSys qbar (↥S × ↥(GK K)) (Rows ι), PathGenerated X ∧
      X.P = point tatePeriodUnit L.ell ∧ Motion (group ι) S X.T := by
  rw [linearIndependent_tatePeriod_iff] at h
  have ne (i : ι) : L.alpha i ≠ 1 := by
    intro e
    exact one_ne_zero (h (fun _ => 1) {i} (by simp [e]) i (by simp))
  have hi (e : ι → ℤ) (he : ∏ i, L.alpha i ^ e i = 1) : e = 0 := by
    refine funext fun i => h e Finset.univ ?_ i (Finset.mem_univ _)
    simpa using congrArg qbar.val he
  choose X path hP hT using fun i => exists_sys_single L i (ne i) S
  refine ⟨RSys.iSum X, (tensorClosed_pathGenerated _ _).iSum path, ?_, motion L hi _ ?_⟩
  · simp [point, hP]
  · intro p σ
    choose g hg hg' using fun i => hT i p σ
    exact ⟨glBlock g, by simp [map_glBlock, hg], by simp [point, map_glBlock, hg']⟩
theorem Obstruction.assemblyStep (pco : PathCharacterObstruction) :
    Obstruction := by
  intro ι _ _ _ ℓ ha hi
  let z (i : ι) := Complex.exp (ℓ i)
  let K := IntermediateField.adjoin ℚ (Set.range z)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact ha i)
  have : NumberField K := NumberField.of_module_finite ℚ K
  let L : LogData K ι :=
    { alpha := fun i => ⟨z i, ha i⟩
      mem := fun i => IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
      ell := ℓ
      exp_ell := fun i => rfl }
  obtain ⟨X, path, hP, motion⟩ := exists_sys L hi Set.univ
  refine pco K _ X path (by simp) _ motion (group_closed _) (group_connected _)
    ((group_definedOver _).mono qbar) _ ?_
  change IsRationalPoint qbar (X.P * (point tatePeriodUnit L.ell)⁻¹)
  rw [hP, mul_inv_cancel]
  exact isRationalPoint_one
end OAI.NumberTheory.Transcendence.Exponential.Kummer
end
end

theorem OMA.solution : OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hFreeLine hCurveTopo hPerfect hProGalois hShrinking hFreeCurve hClosure hCoverReadyQual hCancelToChar hNoPacket
  have hPathCharacterObstruction : OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
    @OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
      hCurveTopo hPerfect hProGalois hShrinking hFreeCurve hClosure hCoverReadyQual hCancelToChar hNoPacket
  have hObstruction : OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
    @OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
      hCurveTopo hPerfect hFreeLine hProGalois hPathCharacterObstruction
  have hLogAIScaled : OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.{0} :=
    @OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{0}
      hObstruction
  have hLogAI : OAI.NumberTheory.Transcendence.Exponential.LogAI.{0} :=
    @OAI.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{0}
      hLogAIScaled
  exact hLogAI
