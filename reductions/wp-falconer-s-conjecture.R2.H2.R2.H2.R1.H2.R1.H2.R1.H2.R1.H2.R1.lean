import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B05 R: F07)
-/
section
open scoped Classical BigOperators
section
namespace OAI
namespace Falconer
private theorem dyadic_nat_rpow (N : ℕ) (t : ℝ) :
    ((2 : ℝ)^N)^t = (2 : ℝ)^((N : ℝ)*t) :=
  (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) N t).symm
private theorem dyadic_square_div (u q : ℝ) :
    ((2 : ℝ)^u)^2/(2 : ℝ)^q = (2 : ℝ)^(2*u-q) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring
theorem descriptorDerivativeScale_le_square (N L : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hLN : L ≤ N) :
    descriptorDerivativeScale N σ L ≤ ((2 : ℝ)^N)^2 := by
  let R := (2 : ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hr : R^σ ≤ R := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hσ1
  have hneg : R^(-50*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hw : max 1 ((2 : ℝ)^L*R^(-50*σ)) ≤ R := by
    apply max_le hR
    calc
      _ ≤ (2 : ℝ)^L*1 := mul_le_mul_of_nonneg_left hneg (by positivity)
      _ ≤ R := by simpa only [mul_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hLN
  change R^σ*max 1 ((2 : ℝ)^L*R^(-50*σ)) ≤ R^2
  exact (mul_le_mul hr hw (by positivity) (by positivity)).trans_eq (by ring)
theorem descriptorDerivativeScale_inverse_ratio (N L : ℕ) {σ q : ℝ}
    (hσ : 0 ≤ σ) (hq : 20*σ*(N : ℝ) ≤ q)
    (hL : (L : ℝ) ≤ q/2+σ*(N : ℝ)) :
    (descriptorDerivativeScale N σ L)^2/(2 : ℝ)^q ≤ ((2 : ℝ)^N)^(-18*σ) := by
  have hσN : 0 ≤ σ*(N : ℝ) := mul_nonneg hσ (Nat.cast_nonneg _)
  by_cases hw : (2 : ℝ)^L*((2 : ℝ)^N)^(-50*σ) ≤ 1
  · have he : descriptorDerivativeScale N σ L = (2 : ℝ)^((N : ℝ)*σ) := by
      rw [descriptorDerivativeScale,max_eq_left hw,mul_one,dyadic_nat_rpow]
    rw [he,dyadic_square_div,dyadic_nat_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  · have he : descriptorDerivativeScale N σ L =
        (2 : ℝ)^((L : ℝ)-49*σ*(N : ℝ)) := by
      rw [descriptorDerivativeScale,max_eq_right (le_of_not_ge hw),
        dyadic_nat_rpow N σ,dyadic_nat_rpow N (-50*σ),← Real.rpow_natCast (2 : ℝ) L,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [he,dyadic_square_div,dyadic_nat_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open PlanarFalconer (PolicyDescriptor)
public noncomputable def descriptorListScale (B : ℝ) (N : ℕ) (σ : ℝ) (L : ℕ)
    (F : Finset PolicyDescriptor) : ℝ :=
  (F.card:ℝ)*B*(8*max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ)))
theorem eventual_descriptor_list_scale (P : ℕ) {B σ : ℝ}
    (hB : 1 ≤ B) (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℕ, ∀ F : Finset PolicyDescriptor,
      F.card ≤ (N+1)^P →
      4 ≤ descriptorDerivativeScale N σ L ∧
      2*(descriptorListScale B N σ L F+1) ≤ descriptorDerivativeScale N σ L := by
  obtain ⟨N₁,hcount⟩ := descriptor_count_subpower P (half_pos hσ)
  obtain ⟨N₂,hconstant⟩ := Regularization.fixed_constant_absorbed (half_pos hσ) (32*B)
  obtain ⟨N₃,hfour⟩ := Regularization.fixed_constant_absorbed hσ 4
  refine ⟨max (max N₁ N₂) N₃,?_⟩
  intro N hN L F hcard
  have h₁ := hcount N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) F hcard
  have h₂ := hconstant N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have h₃ := hfour N ((le_max_right _ _).trans hN)
  let W := max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ))
  have hW : 1 ≤ W := le_max_left _ _
  have hprod : (F.card:ℝ)*(32*B) ≤ ((2:ℝ)^N)^σ := by
    calc
      _ ≤ ((2:ℝ)^N)^(σ/2)*((2:ℝ)^N)^(σ/2) :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hscale : 4 ≤ descriptorDerivativeScale N σ L := by
    exact h₃.trans (le_mul_of_one_le_right (by positivity) hW)
  have hlist : descriptorListScale B N σ L F ≤ descriptorDerivativeScale N σ L/4 := by
    have hh := mul_le_mul_of_nonneg_right hprod (show 0 ≤ W from zero_le_one.trans hW)
    change (F.card:ℝ)*B*(8*W) ≤ ((2:ℝ)^N)^σ*W/4
    nlinarith
  exact ⟨hscale,by linarith⟩
theorem eventual_far_split_scales (d : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L h t : ℕ, L ≤ N → h ≤ t →
      20*σ*(N:ℝ) ≤ (t:ℝ)-h → 2*(L:ℝ) ≤ (t:ℝ)-h →
      ∀ D : ℝ, 1 ≤ D → D ≤ descriptorDerivativeScale N σ L →
      h+6 ≤ t ∧ D ≤ ((2:ℝ)^N)^2 ∧
      D^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ)) ∧
      D^2 ≤ (2:ℝ)^t*farMinimumLength d h ∧
      ((2:ℝ)^N)^(16*σ) ≤ (2:ℝ)^t*farMinimumLength d h ∧
      1 ≤ ((2:ℝ)^t/4)*farMinimumLength d h ∧
      D^2/(((2:ℝ)^t/4)*farMinimumLength d h) ≤ ((2:ℝ)^N)^(-16*σ) := by
  obtain ⟨N₀,hlarge⟩ := Regularization.fixed_constant_absorbed (by positivity : 0 < 18*σ) 64
  refine ⟨N₀,?_⟩
  intro N hN L h t hLN hht hgap hlength D hD hDs
  let R := (2:ℝ)^N
  let gap : ℝ := (t:ℝ)-h
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := by dsimp [R]; positivity
  have hσN : 0 ≤ σ*(N:ℝ) := mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hrat := descriptorDerivativeScale_inverse_ratio N L hσ.le hgap
    (show (L:ℝ) ≤ gap/2+σ*(N:ℝ) by dsimp [gap]; linarith)
  have hratD : D^2/(2:ℝ)^gap ≤ R^(-18*σ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hD) hDs 2)
      (by positivity)).trans hrat
  have h64 : (64:ℝ) ≤ R^(18*σ) := hlarge N hN
  have h18 : R^(18*σ) ≤ (2:ℝ)^gap := by
    rw [show R^(18*σ) = (2:ℝ)^((N:ℝ)*(18*σ)) from
      (Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (18*σ)).symm]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [gap]
    nlinarith
  have hgap6 : (6:ℝ) ≤ gap := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
    convert h64.trans h18 using 1
    · rfl
    · norm_num
  have hht6 : h+6 ≤ t := by
    have hh : (h:ℝ)+6 ≤ t := by dsimp [gap] at hgap6; linarith
    exact_mod_cast hh
  have hsmall : R^(-18*σ) ≤ (64:ℝ)⁻¹ := by
    rw [show -18*σ = -(18*σ) by ring,Real.rpow_neg hRp.le]
    exact (inv_le_inv₀ (by positivity : 0 < R^(18*σ)) (by norm_num : (0:ℝ) < 64)).mpr h64
  have hband : D^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ)) := by
    have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^gap)).mp (hratD.trans hsmall)
    have he : (2:ℝ)^((t:ℝ)-(h+6:ℕ)) = (2:ℝ)^gap/64 := by
      rw [Nat.cast_add,Nat.cast_ofNat,show (t:ℝ)-((h:ℝ)+6) = gap-6 by dsimp [gap]; ring,
        Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [he]
    nlinarith
  have hden : ((2:ℝ)^t/4)*farMinimumLength d h = ((d:ℝ)+1)*(2:ℝ)^gap := by
    unfold farMinimumLength
    rw [← Real.rpow_natCast (2:ℝ) t]
    calc
      _ = ((d:ℝ)+1)*((2:ℝ)^(t:ℝ)*(2:ℝ)^(-(h:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; rfl
  have hdenle : (2:ℝ)^gap ≤ ((2:ℝ)^t/4)*farMinimumLength d h := by
    rw [hden]
    exact le_mul_of_one_le_left (by positivity)
      (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hratioOne : R^(-18*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hDsquare : D^2 ≤ (2:ℝ)^gap :=
    (div_le_one (by positivity : 0 < (2:ℝ)^gap)).mp (hratD.trans hratioOne)
  have hlargeD : D^2 ≤ (2:ℝ)^t*farMinimumLength d h := by
    have hp : 0 ≤ (2:ℝ)^t*farMinimumLength d h := by unfold farMinimumLength; positivity
    exact (hDsquare.trans hdenle).trans (by linarith)
  have hfreq : R^(16*σ) ≤ (2:ℝ)^gap := by
    apply (Real.rpow_le_rpow_of_exponent_le hR (by linarith : 16*σ ≤ 18*σ)).trans h18
  have hfreqLarge : R^(16*σ) ≤ (2:ℝ)^t*farMinimumLength d h := by
    have hp : 0 ≤ (2:ℝ)^t*farMinimumLength d h := by unfold farMinimumLength; positivity
    exact (hfreq.trans hdenle).trans (by linarith)
  have hone : 1 ≤ ((2:ℝ)^t/4)*farMinimumLength d h :=
    (one_le_pow₀ hD).trans (hDsquare.trans hdenle)
  refine ⟨hht6,hDs.trans (descriptorDerivativeScale_le_square N L hσ.le hσ1 hLN),
    hband,hlargeD,hfreqLarge,hone,?_⟩
  exact ((div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) hdenle).trans hratD).trans
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith : -18*σ ≤ -16*σ))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor remainingPolicyDescriptors descriptorLength)
public structure PolicyJetData (m : ℕ) where
  Q : DyadicCube (m+3)
  unit : Q.side = 1
  ρ : Measure (Space (m+3))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  regular : Regularization.RegularizedProfileData Q ρ N s lam profile
  N_pos : 0 < N
  σ : ℝ
  J : ℕ
  i : ℕ
  q : ℕ
  q_pos : 0 < q
  policy : ℕ → ℝ
  a₀ : ℕ
  t₀ : ℕ
  a : ℕ
  t : ℕ
  base_left : a₀ ≤ a
  base_right : t ≤ t₀
  base_N : t₀ ≤ N
  X : List (Fin (m+3) → Bool)
  Y : List (Fin (m+3) → Bool)
  X_length : X.length = a
  Y_length : Y.length = a
  masks : PolicyDescriptor → Finset (Sphere (m+3))
  separated : ∀ b ∈ remainingPolicyDescriptors policy N q a₀ t₀ a,
    ∀ w ∈ masks b, ∀ z ∈ masks b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z
  Z : ℝ
  Z_pos : 0 < Z
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def list (P : PolicyJetData m) :=
  remainingPolicyDescriptors P.policy P.N P.q P.a₀ P.t₀ P.a
public noncomputable def longest (P : PolicyJetData m) := P.list.sup descriptorLength
public noncomputable def splitDepth (P : PolicyJetData m) :=
  P.t-2*PlanarFalconer.sourceFarBuffer P.N P.longest P.σ
theorem list_card (P : PolicyJetData m) : P.list.card ≤ (P.N+1)^3 :=
  PlanarFalconer.remainingPolicyDescriptors_card P.policy P.q_pos
theorem longest_le_N (P : PolicyJetData m) : P.longest ≤ P.N := by
  apply Finset.sup_le
  intro b hb
  have hbase := (Finset.mem_filter.mp hb).1
  have hh := PlanarFalconer.policyDescriptor_twice_length P.policy P.q_pos hbase
  have := P.base_N
  omega
theorem split_gap (P : PolicyJetData m) (hfar : P.a < P.splitDepth) :
    20*P.σ*(P.N:ℝ) ≤ (P.t:ℝ)-P.splitDepth ∧
      2*(P.longest:ℝ) ≤ (P.t:ℝ)-P.splitDepth := by
  have ht : 2*PlanarFalconer.sourceFarBuffer P.N P.longest P.σ ≤ P.t := by
    change P.a < P.t-2*PlanarFalconer.sourceFarBuffer P.N P.longest P.σ at hfar
    omega
  have he : (P.t:ℝ)-P.splitDepth =
      2*(PlanarFalconer.sourceFarBuffer P.N P.longest P.σ:ℝ) := by
    rw [splitDepth,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he]
  have hs := PlanarFalconer.sourceFarBuffer_ge_slack P.N P.longest P.σ
  have hl : (P.longest:ℝ) ≤ (PlanarFalconer.sourceFarBuffer P.N P.longest P.σ:ℝ) :=
    Nat.cast_le.mpr (PlanarFalconer.sourceFarBuffer_ge_length P.N P.longest P.σ)
  constructor <;> linarith
public noncomputable def farThreshold (B σ : ℝ) (hB : 1 ≤ B) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (m : ℕ) : ℕ :=
  max (Classical.choose (eventual_descriptor_list_scale 3 hB hσ))
    (Classical.choose (eventual_far_split_scales (m+3) hσ hσ1))
public noncomputable def farData (P : PolicyJetData m) (B : ℝ)
    (hB : 1 ≤ B) (hσ : 0 < P.σ) (hσ1 : P.σ ≤ 1)
    (hN : farThreshold B P.σ hB hσ hσ1 m ≤ P.N)
    (hfar : P.a < P.splitDepth) (loss : ℝ) (hloss : 0 ≤ loss) : JetStateFarData m B := by
  let Dmask := 8*max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ))
  let E := descriptorListScale B P.N P.σ P.longest P.list
  have hlist := (Classical.choose_spec (eventual_descriptor_list_scale 3 hB hσ)) P.N
    ((le_max_left _ _).trans hN) P.longest P.list P.list_card
  have hE : 0 ≤ E := by dsimp [E,descriptorListScale]; positivity
  have hD : 1 ≤ 2*(E+1) := by linarith
  have hs := (Classical.choose_spec (eventual_far_split_scales (m+3) hσ hσ1)) P.N
    ((le_max_right _ _).trans hN) P.longest P.splitDepth P.t P.longest_le_N
    (Nat.sub_le _ _) (P.split_gap hfar).1 (P.split_gap hfar).2 (2*(E+1)) hD hlist.2
  refine {
    Q := P.Q, unit := P.unit, ρ := P.ρ, profile := P.profile, N := P.N,
    s := P.s, lam := P.lam, regular := P.regular, N_pos := P.N_pos,
    a := P.a, h := P.splitDepth, t := P.t, ah := hfar.le, ht := hs.1,
    tN := P.base_right.trans P.base_N, σ := P.σ, J := P.J, i := P.i,
    q := P.q, policy := P.policy, X := P.X, Y := P.Y,
    X_length := P.X_length, Y_length := P.Y_length,
    F := P.list, masks := P.masks, separated := P.separated,
    child_list := ?_, Dq := 1, Dmask := Dmask, E := E, Z := P.Z,
    Dq_nonneg := by norm_num, Dmask_one := ?_, Z_pos := P.Z_pos,
    scale_one := hD, mask_scale := ?_, list_scale := le_rfl,
    κ := 16*P.σ, loss := loss, loss_nonneg := hloss,
    scale_upper := hs.2.1, band_scale := hs.2.2.1,
    large_scale := hs.2.2.2.1, large_frequency := hs.2.2.2.2.1,
    shell_one := hs.2.2.2.2.2.1,
    shell_scale := by simpa only [neg_mul] using hs.2.2.2.2.2.2 }
  · intro b hb
    have hab : P.a ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
    exact PlanarFalconer.minimal_policy_list_survives P.policy P.q_pos
      (P.base_left.trans hab) P.base_right hab
  · have hh : 1 ≤ max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)) := le_max_left _ _
    dsimp [Dmask]
    linarith
  · intro b hb
    exact descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
public def atFrequency (P : PolicyJetData m) (v : ℕ) (hv : v ≤ P.t₀) : PolicyJetData m :=
  { P with t := v, base_right := hv }
public def positiveSuccessor (P : PolicyJetData m) (v : ℕ) (hv : v ≤ P.t₀) (i : ℕ) : PolicyJetData m :=
  { P with
    a₀ := P.a
    t₀ := v
    t := v
    i := i
    base_left := le_rfl
    base_right := le_rfl
    base_N := hv.trans P.base_N
    separated := by
      intro b hb
      apply P.separated b
      obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr
        ⟨PlanarFalconer.policyDescriptorList_mono P.policy P.base_left hv hb,ha⟩ }
public noncomputable def positiveCount (P : PolicyJetData m) (w₀ : Sphere (m+3)) : ℝ :=
  (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
    P.N P.σ P.J P.i P.q P.a P.t P.X P.Y).toReal
public noncomputable def maskedLaw (P : PolicyJetData m) (w₀ : Sphere (m+3)) : Measure ℝ :=
  maskedCellDistance w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list
    P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
public structure MaskJetExpansion (ι : Type) (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  index : Type
  finite : Fintype index
  term : index → MaskJetTerm ι d E
public instance instFintypeMaskJetExpansionIndex {ι : Type} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : MaskJetExpansion ι d E) : Fintype S.index := S.finite
namespace MaskJetExpansion
variable {ι : Type} {X E H : Type*} {d : ℕ}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public noncomputable def value (S : MaskJetExpansion ι d E)
    (B : ι → X → Space d → ℂ) (x : X) (z : E) : ℂ :=
  ∑ a : S.index, (S.term a).value B x z
public def HasOrder (S : MaskJetExpansion ι d E) (K : ℕ) : Prop :=
  ∀ a, (S.term a).order ≤ K
public noncomputable def product : MaskJetExpansion ι d (Space d) where
  index := Unit
  finite := inferInstance
  term := fun _ => ⟨fun _ => 1,id,fun _ => MaskJetIndex.zero d,contDiff_const,contDiff_id⟩
@[simp] theorem product_value (B : ι → X → Space d → ℂ) (x : X) (z : Space d) :
    (product : MaskJetExpansion ι d (Space d)).value B x z = ∏ i, B i x z := by
  change (∑ _a : Unit, (1:ℂ)*∏ i, (MaskJetIndex.zero d).value (B i x) z) = _
  simp
public noncomputable def mulFixed (S : MaskJetExpansion ι d E) (c : E → ℂ)
    (hc : ContDiff ℝ ∞ c) : MaskJetExpansion ι d E :=
  ⟨S.index,S.finite,fun a => (S.term a).mulFixed c hc⟩
@[simp] theorem mulFixed_value (S : MaskJetExpansion ι d E) (c : E → ℂ)
    (hc : ContDiff ℝ ∞ c) (B : ι → X → Space d → ℂ) (x : X) (z : E) :
    (S.mulFixed c hc).value B x z = c z*S.value B x z := by
  change (∑ a : S.index, ((S.term a).mulFixed c hc).value B x z) = _
  simp only [MaskJetTerm.mulFixed_value,← Finset.mul_sum]
  rfl
public noncomputable def pullback (S : MaskJetExpansion ι d E) (g : H → E)
    (hg : ContDiff ℝ ∞ g) : MaskJetExpansion ι d H :=
  ⟨S.index,S.finite,fun a => (S.term a).pullback g hg⟩
@[simp] theorem pullback_value (S : MaskJetExpansion ι d E) (g : H → E)
    (hg : ContDiff ℝ ∞ g) (B : ι → X → Space d → ℂ) (x : X) (z : H) :
    (S.pullback g hg).value B x z = S.value B x (g z) := rfl
public noncomputable def sum {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E) :
    MaskJetExpansion ι d E :=
  ⟨(j : J) × (S j).index,inferInstance,fun a => (S a.1).term a.2⟩
@[simp] theorem sum_value {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    (B : ι → X → Space d → ℂ) (x : X) (z : E) :
    (sum S).value B x z = ∑ j, (S j).value B x z :=
  Fintype.sum_sigma _
public noncomputable def derivative [DecidableEq ι] (S : MaskJetExpansion ι d E)
    (v : E) : MaskJetExpansion ι d E :=
  ⟨S.index × (Unit ⊕ (ι × Fin d)),inferInstance,
    fun a => (S.term a.1).derivativeTerm v a.2⟩
public noncomputable def laplacian [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) : MaskJetExpansion ι d E :=
  sum (fun j => (S.derivative (v j)).derivative (v j))
public noncomputable def iteratedLaplacian [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) (j : ℕ) : MaskJetExpansion ι d E :=
  (fun T : MaskJetExpansion ι d E => T.laplacian v)^[j] S
public noncomputable def stationaryJet [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) : MaskJetExpansion ι d (Space (m+3)) :=
  let T := (S.pullback (safeStationaryChart m) (safeStationaryChart_contDiff m)).mulFixed
    (SmoothSeparation.stationaryJointDensity m) (SmoothSeparation.stationaryJointDensity_contDiff m)
  let U := (T.iteratedLaplacian (verticalDirections (m+2)) j).pullback
    (fun e => (e,(0 : Space (m+2)))) (contDiff_id.prodMk contDiff_const)
  U.mulFixed (SmoothSeparation.stationaryJetMultiplier m j)
    (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
public noncomputable def inverse [DecidableEq ι] (m : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) : ℕ → MaskJetExpansion ι d (Space (m+3))
  | 0 => S.mulFixed (fun e => (sphereStationaryConstant (m+2))⁻¹*(stationaryPatchMask m e : ℂ))
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)))
  | j+1 => (sum (fun h : Fin (j+1) => (inverse m S (j-h)).stationaryJet m (h+1))).mulFixed
      (fun _ => -(sphereStationaryConstant (m+2))⁻¹) contDiff_const
termination_by j => j
decreasing_by omega
public def HasPointAt (S : MaskJetExpansion ι d E) (z : E) (p : Space d) : Prop :=
  ∀ a, (S.term a).point z = p
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
variable {d : ℕ}
public noncomputable def normalizedValue (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℝ) (z : Space d) : ℂ :=
  (r^j.order * (iteratedFDeriv ℝ j.order f z) j.vectors : ℝ)
end MaskJetIndex
namespace MaskJetTerm
variable {ι X E : Type*} {d : ℕ} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public noncomputable def radiusCoefficient (T : MaskJetTerm ι d E) (r : ι → ℝ) (z : E) : ℂ :=
  T.coefficient z * ((∏ i, (r i)⁻¹^(T.jet i).order : ℝ) : ℂ)
end MaskJetTerm
namespace MaskJetExpansion
variable {ι : Type} {X E : Type*} {d : ℕ} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
public noncomputable def northRotation {n : ℕ} (u : Sphere (n+1)) :
    Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) :=
  (ℝ ∙ ((u : Space (n+1))-(gnomonicChart (0 : Space n) : Space (n+1))))ᗮ.reflection
theorem northRotation_apply {n : ℕ} (u : Sphere (n+1)) :
    northRotation u u = (gnomonicChart (0 : Space n) : Space (n+1)) := by
  exact Submodule.reflection_sub (by rw [sphere_norm,sphere_norm])
public noncomputable def reverseNorthRotation {n : ℕ} (u : Sphere (n+1)) :
    Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) :=
  (LinearIsometryEquiv.neg ℝ).trans (northRotation u)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def rotatedInverseAmplitude (m : ℕ) (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3))
    (B : Space (m+3) → ℂ) (j : ℕ) (w : Space (m+3)) : ℂ :=
  localInverseAmplitude m (B ∘ T.symm) j (T w)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
variable {d : ℕ}
public noncomputable def mapIsometry (j : MaskJetIndex d) (T : Space d ≃ₗᵢ[ℝ] Space d) : MaskJetIndex d where
  order := j.order
  vectors := fun i => T (j.vectors i)
  norm_vectors := fun i => by rw [T.norm_map]; exact j.norm_vectors i
end MaskJetIndex
namespace MaskJetExpansion
variable {ι : Type} {X : Type*} [Fintype ι] [DecidableEq ι]
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι τ : Type} {d : ℕ} {E H : Type*}
  [Fintype ι] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def GeometryCoveredBy (S : MaskJetExpansion ι d E) (T : MaskJetExpansion τ d E) : Prop :=
  ∀ a, ∃ b, (S.term a).coefficient = (T.term b).coefficient ∧
    (S.term a).point = (T.term b).point
end Falconer.MaskJetExpansion
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι : Type} {d : ℕ} {E H X : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public noncomputable def seed (k : ι → MaskJetIndex d) : MaskJetExpansion ι d (Space d) where
  index := Unit
  finite := inferInstance
  term := fun _ => ⟨fun _ => 1,id,k,contDiff_const,contDiff_id⟩
public def OrdersExtend (S : MaskJetExpansion ι d E) (k : ι → MaskJetIndex d) : Prop :=
  ∀ a i, (k i).order ≤ ((S.term a).jet i).order
end Falconer.MaskJetExpansion
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetIndex
open Set
open scoped ContDiff
variable {d : ℕ}
public noncomputable def scaledValue (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℂ) (z : Space d) : ℂ :=
  r^j.order • j.value f z
theorem scaledValue_contDiff (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (j.scaledValue r f) :=
  (show ContDiff ℝ ∞ (fun z => r^j.order • j.value f z) from
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space d => r^j.order)).smul
      (j.value_contDiff hf))
public noncomputable def jetEvaluation (j : MaskJetIndex d) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin j.order => Space d) ℂ) →L[ℝ] ℂ where
  toFun L := L j.vectors
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const j.vectors
end Falconer.MaskJetIndex
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι : Type} {d : ℕ} {E H : Type*}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def inverseMultiplicity (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => ∑ h : Fin (j+1), inverseMultiplicity n (j-h) * n^((h:ℕ)+1)
termination_by j => j
decreasing_by omega
end Falconer.MaskJetExpansion
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
namespace MaskJetIndex
end MaskJetIndex
namespace MaskJetExpansion
variable {ι : Type} {X : Type*} [Fintype ι] [DecidableEq ι]
public noncomputable def seededRadiusWeight (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (a : ((seed k).inverse m j).index) : ℝ :=
  ∏ i, (r i)⁻¹^(((((seed k).inverse m j).term a).jet i).order-(k i).order)
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def normalizedAngular (A : ℝ) {d : ℕ} (B : Space d → ℂ) : Space d → ℂ :=
  fun z => A⁻¹ • B z
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
public noncomputable def weightedInverseDisplacementSum (m J : ℕ) (r : ℝ)
    (z : Space (m+3)) (B : Space (m+3) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J+1),
    ((r^(((m+2 : ℕ) : ℝ)/2)*(r^j)⁻¹*(‖z‖^j)⁻¹ : ℝ) : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space (m+3)) z : ℂ))*
          localInverseAmplitude m B j w ∂sphereMeasure (m+3)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
public noncomputable def scaledWeightedInverseSum (m J : ℕ) (s r : ℝ)
    (z : Space (m+3)) (B : Space (m+3) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J+1),
    (((r*s)^(((m+2 : ℕ) : ℝ)/2)*((r*s)^j)⁻¹*((‖z‖/s)^j)⁻¹ : ℝ) : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space (m+3)) z : ℂ))*
          localInverseAmplitude m B j w ∂sphereMeasure (m+3)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
public noncomputable def scaledDistanceKernel (m : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) : ℂ :=
  (((dist z.1 z.2/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
    Complex.exp (Complex.I*((r*dist z.1 z.2 : ℝ) : ℂ))*B z.1 z.2 (NormedSpace.normalize (z.1-z.2))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def descriptorPairAmplitude {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (x y w : Space d) : ℂ :=
  (descriptorAmbientProduct Q ρ f N σ J i B S x w : ℂ)*
    (descriptorAmbientProduct Q ρ f N σ J i B S y w : ℂ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
end DescriptorJetSymbol
public noncomputable def descriptorRootSymbol (n : ℕ) (F : Finset PolicyDescriptor) (L : ℕ) :
    DescriptorJetSymbol n 0 L F 1 :=
  DescriptorJetSymbol.base F 0 L 1 (by norm_num) (fun _ => 1) measurable_const (by simp)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public abbrev RootInverseIndex (m j : ℕ) (F : Finset PolicyDescriptor) :=
  ((MaskJetExpansion.product : MaskJetExpansion ({b // b ∈ F} ⊕ {b // b ∈ F})
    (m+3) (Space (m+3))).inverse m j).index
public noncomputable def rootInverseTerm (m j : ℕ) (F : Finset PolicyDescriptor)
    (a : RootInverseIndex m j F) :=
  (((MaskJetExpansion.product : MaskJetExpansion ({b // b ∈ F} ⊕ {b // b ∈ F})
    (m+3) (Space (m+3))).inverse m j).term a)
public noncomputable def rootInverseLeftJets (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ F then ((rootInverseTerm m j F a).jet (.inl ⟨b,hb⟩)).mapIsometry T.symm
    else MaskJetIndex.zero (m+3)
public noncomputable def rootInverseRightJets (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ F then ((rootInverseTerm m j F a).jet (.inr ⟨b,hb⟩)).mapIsometry T.symm
    else MaskJetIndex.zero (m+3)
public structure RotatedRootSymbols (m j L : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (A : ℝ) where
  left : RootInverseIndex m j F → DescriptorJetSymbol (m+1) (2*j) L F 1
  right : RootInverseIndex m j F → DescriptorJetSymbol (m+1) (2*j) L F 1
  left_jet : ∀ a, (left a).jet = rootInverseLeftJets m j F T a
  right_jet : ∀ a, (right a).jet = rootInverseRightJets m j F T a
  left_angular : ∀ a, (left a).angular = normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T)
  right_angular : ∀ a, (right a).angular = fun _ => 1
  left_spatial : ∀ a, (left a).spatial = fun _ => 1
  right_spatial : ∀ a, (right a).spatial = fun _ => 1
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public noncomputable def rootInverseRadii (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ) :
    {b // b ∈ F} ⊕ {b // b ∈ F} → ℝ :=
  Sum.elim (fun b => descriptorMaskRadius N σ b) (fun b => descriptorMaskRadius N σ b)
public noncomputable def rootInverseWeight (m j : ℕ) (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ)
    (a : RootInverseIndex m j F) : ℝ :=
  ∏ b, (rootInverseRadii F N σ b)⁻¹^((rootInverseTerm m j F a).jet b).order
namespace RotatedRootSymbols
variable {m j L : ℕ} {F : Finset PolicyDescriptor}
  {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} {A : ℝ}
end RotatedRootSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def scaledInverseTerm (m j : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) : ℂ :=
  (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
    ∫ w : Sphere (m+3),
      Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
        localInverseAmplitude m (B z.1 z.2) j w ∂sphereMeasure (m+3)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
public noncomputable def rotatedScaledWeightedInverseSum (m J : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (s r : ℝ)
    (z : Space (m+3)) (B : Space (m+3) → ℂ) : ℂ :=
  scaledWeightedInverseSum m J s r (T z) (B ∘ T.symm)
public noncomputable def rotatedScaledInverseTerm (m j : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) : ℂ :=
  (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
    ∫ w : Sphere (m+3),
      Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
        rotatedInverseAmplitude m T (B z.1 z.2) j w ∂sphereMeasure (m+3)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
end MaskJetIndex
namespace SmoothSeparation
variable {X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public noncomputable def scaleTerms (S : SmoothSeparation X Y E) (c : S.index → ℂ) :
    SmoothSeparation X Y E where
  index := S.index
  finite := S.finite
  left := fun i x z => c i*S.left i x z
  right := S.right
  left_smooth := fun i x => contDiff_const.mul (S.left_smooth i x)
  right_smooth := S.right_smooth
end SmoothSeparation
variable {ι τ : Type} {X Y : Type*} [Fintype ι] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {ι τ : Type} {X Y : Type*} [Fintype ι] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ]
public noncomputable abbrev seededPairJets (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3)) :
    MaskJetExpansion (ι ⊕ τ) (m+3) (Space (m+3)) :=
  (MaskJetExpansion.seed k).inverse m j
public noncomputable def seededJetSeparation (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (B : ι → X → Space (m+3) → ℂ)
    (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y)) :
    SmoothSeparation X Y (Space (m+3)) where
  index := (seededPairJets m j k).index
  finite := inferInstance
  left := fun a x z => ((seededPairJets m j k).term a).coefficient z *
    ∏ i, (((seededPairJets m j k).term a).jet (.inl i)).scaledValue (r (.inl i)) (B i x) z
  right := fun a y z =>
    ∏ i, (((seededPairJets m j k).term a).jet (.inr i)).scaledValue (r (.inr i)) (C i y) z
  left_smooth := fun a x => ((seededPairJets m j k).term a).coefficient_smooth.mul
    (contDiff_prod (fun i _ => MaskJetIndex.scaledValue_contDiff _ _ _ (hB i x)))
  right_smooth := fun _a y =>
    contDiff_prod (fun i _ => MaskJetIndex.scaledValue_contDiff _ _ _ (hC i y))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public abbrev DescriptorInverseLabel (F : Finset PolicyDescriptor) := Unit ⊕ {b // b ∈ F}
public noncomputable def descriptorInverseSeed {m KL KR L : ℕ} {F G : Finset PolicyDescriptor}
    {D : ℝ} (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) :
    DescriptorInverseLabel F ⊕ DescriptorInverseLabel G → MaskJetIndex (m+3) :=
  Sum.elim (Sum.elim (fun _ => MaskJetIndex.zero (m+3)) (fun b => f.jet b))
    (Sum.elim (fun _ => MaskJetIndex.zero (m+3)) (fun b => g.jet b))
namespace MaskJetExpansion
variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
end MaskJetExpansion
namespace DescriptorJetSymbol
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def inverseLeftJets (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ F then
    (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
      (.inl (.inr ⟨b,hb⟩)) else MaskJetIndex.zero (m+3)
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace MaskJetExpansion
variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
end MaskJetExpansion
namespace DescriptorJetSymbol
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def inverseRightJets (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ G then
    (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
      (.inr (.inr ⟨b,hb⟩)) else MaskJetIndex.zero (m+3)
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {m K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def seedJet (f : DescriptorJetSymbol (m+1) K L F D) :
    DescriptorInverseLabel F → MaskJetIndex (m+3) :=
  Sum.elim (fun _ => MaskJetIndex.zero (m+3)) (fun b => f.jet b)
public noncomputable def seedRadius (_f : DescriptorJetSymbol (m+1) K L F D)
    (N : ℕ) (σ : ℝ) : DescriptorInverseLabel F → ℝ :=
  Sum.elim (fun _ => D⁻¹) (fun b => descriptorMaskRadius N σ b)
public noncomputable def seedMask (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))) :
    DescriptorInverseLabel F → Space (m+3) → Space (m+3) → ℂ :=
  Sum.elim (fun _ _ => f.angular)
    (fun b x z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ))
 theorem seedMask_smooth (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (a : DescriptorInverseLabel F) (x : Space (m+3)) :
    ContDiff ℝ ∞ (f.seedMask Q ρ profile N σ J i S a x) := by
  cases a with
  | inl a => exact f.angular_smooth
  | inr b =>
    exact Complex.ofRealCLM.contDiff.comp
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)
end DescriptorJetSymbol
public noncomputable def descriptorInverseSeparation {m KL KR L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j : ℕ) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))) :
    SmoothSeparation (Space (m+3)) (Space (m+3)) (Space (m+3)) :=
  seededJetSeparation m j (descriptorInverseSeed f g)
    (Sum.elim (f.seedRadius N σ) (g.seedRadius N σ))
    (f.seedMask Q ρ profile N σ J i S) (g.seedMask Q ρ profile N σ J i S)
    (f.seedMask_smooth Q ρ profile N σ J i S) (g.seedMask_smooth Q ρ profile N σ J i S)
namespace DescriptorJetSymbol
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def descriptorInverseRadius
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (N : ℕ) (σ : ℝ) : DescriptorInverseLabel F ⊕ DescriptorInverseLabel G → ℝ :=
  Sum.elim (f.seedRadius N σ) (g.seedRadius N σ)
public noncomputable def descriptorInverseWeight
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j N : ℕ) (σ : ℝ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) : ℝ :=
  MaskJetExpansion.seededRadiusWeight m j (descriptorInverseSeed f g)
    (descriptorInverseRadius f g N σ) a
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open PlanarFalconer (PolicyDescriptor)
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public abbrev DescriptorInverseIndex
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ) :=
  ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index
public structure DescriptorInverseSymbols
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j R : ℕ) (A B : ℝ) where
  left : DescriptorInverseIndex f g j → DescriptorJetSymbol (m+1) (KL+2*j) R F D
  right : DescriptorInverseIndex f g j → DescriptorJetSymbol (m+1) (KR+2*j) R G D
  left_jet : ∀ a, (left a).jet = f.inverseLeftJets g j a
  right_jet : ∀ a, (right a).jet = f.inverseRightJets g j a
  left_spatial : ∀ a, (left a).spatial = f.spatial
  right_spatial : ∀ a, (right a).spatial = g.spatial
  left_angular : ∀ a, (left a).angular = normalizedAngular A
    (fun z => (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).coefficient z *
      (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
        (.inl (.inl ()))).scaledValue D⁻¹ f.angular z))
  right_angular : ∀ a, (right a).angular = normalizedAngular B
    (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
      (.inr (.inl ()))).scaledValue D⁻¹ g.angular)
namespace DescriptorInverseSymbols
variable {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
public noncomputable def coefficient (_T : DescriptorInverseSymbols f g j R A B)
    (N : ℕ) (σ Af Ag U V : ℝ) (a : DescriptorInverseIndex f g j) : ℝ :=
  descriptorInverseWeight f g j N σ a * (U*A) * (V*B) * Af⁻¹ * Ag⁻¹
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def spatialFourier (f : DescriptorJetSymbol n K L F D)
    (s : ℝ) (ξ : Space (n+2)) : DescriptorJetSymbol n K L F D :=
  f.spatialMultiplier (spatialFourierPhase s ξ) (by unfold spatialFourierPhase; fun_prop)
    (fun x => (spatialFourierPhase_norm s ξ x).le)
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
public noncomputable def relax {n K K' L L' : ℕ} {F : Finset PolicyDescriptor} {D D' : ℝ}
    (f : DescriptorJetSymbol n K L F D) (hK : K ≤ K') (hL : L' ≤ L)
    (hD : 0 ≤ D) (hDD' : D ≤ D') : DescriptorJetSymbol n K' L' F D' where
  jet := f.jet
  order_le := f.order_le.trans hK
  angular := f.angular
  angular_smooth := f.angular_smooth
  angular_derivative := fun t ht w => (f.angular_derivative t (ht.trans hL) w).trans
    (pow_le_pow_left₀ hD hDD' t)
  angular_control := {
    measurable := f.angular_control.measurable
    bound := f.angular_control.bound
    smooth := f.angular_control.smooth
    derivative := by
      intro e t ht x y hy u hu
      exact (f.angular_control.derivative e t (ht.trans hL) x y hy u hu).trans
        (by simpa only [one_mul] using pow_le_pow_left₀ hD hDD' t) }
  spatial := f.spatial
  spatial_measurable := f.spatial_measurable
  spatial_bound := f.spatial_bound
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
public abbrev DescriptorInverseFamilyIndex {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F D)
    (g : DescriptorJetSymbol (m+1) K L G D) (k : ℕ) :=
  (j : Fin (k+1)) × DescriptorInverseIndex f g j.val
public noncomputable def descriptorInverseShellCost {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F D)
    (g : DescriptorJetSymbol (m+1) K L G D)
    (k : ℕ) (A B : Fin (k+1) → ℝ) (Af Ag U δ W : ℝ)
    (hδ : 0 < δ) (hW : 0 < W) : ℝ :=
  (Fintype.card (DescriptorInverseFamilyIndex f g k) : ℝ)*
    ∑ z : DescriptorInverseFamilyIndex f g k,
      ((|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))^2*
        (spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
public abbrev RootInverseFamilyIndex (m k : ℕ) (F : Finset PolicyDescriptor) :=
  (j : Fin (k+1)) × RootInverseIndex m j.val F
public noncomputable def rotatedInverseShellCost (m k : ℕ) (F : Finset PolicyDescriptor)
    (A : Fin (k+1) → ℝ) (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) : ℝ :=
  (Fintype.card (RootInverseFamilyIndex m k F) : ℝ)*
    ∑ z : RootInverseFamilyIndex m k F,
      ((|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))^2*
        (spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2
public noncomputable def rotatedInverseNormalizedSum {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) (M P a v r : ℝ) : ℂ :=
  ∑ z : RootInverseFamilyIndex m k F,
    ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
      (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
      ((rootInverseWeight m z.1.val F N σ z.2*(U*A z.1)*U : ℝ) : ℂ)*
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW z.1.val)
          (spatialEndpointFamily μ M s (((H z.1).left z.2).value Q ρ profile N σ J i S U))
          (spatialEndpointFamily ν P s
            (fun x w => star (((H z.1).right z.2).value Q ρ profile N σ J i S U x w))) r
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
public noncomputable def energy (D : JetStateFarData m B) {K L : ℕ}
    (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (Ψ : ℝ → ℝ) : ℝ :=
  jetStateEnergy D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.Z
    (D.ρ.restrict (D.Q.descendant D.X).carrier) (D.ρ.restrict (D.Q.descendant D.Y).carrier)
    (profileModelMass D.profile D.N D.a) (profileModelMass D.profile D.N D.a) D.a D.t Ψ f g
public noncomputable def nearBound (D : JetStateFarData m B) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ) *
    ((2:ℝ)^D.N)^(-2*(profileExcess (d := m+3) D.profile D.N D.h-
      profileExcess (d := m+3) D.profile D.N D.a)+4*(((m+3:ℕ):ℝ)+1)*D.lam)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
      childJetStateMaximum (m+1) K L D.Dq (D.F.filter (fun b => D.h < PlanarFalconer.descriptorAnchor b))
        D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.Z D.X D.Y (D.h-D.a)
        (profileModelMass D.profile D.N D.h) D.h D.t Ψ)
end JetStateFarData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
public noncomputable def envelope (D : JetStateFarData m B) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  jetStateEnvelope (m+1) K L D.Dq D.F D.F D.Q D.ρ (fun t => D.profile (t/D.N))
    D.N D.σ D.J D.i D.masks D.Z
    (D.ρ.restrict (D.Q.descendant D.X).carrier) (D.ρ.restrict (D.Q.descendant D.Y).carrier)
    (profileModelMass D.profile D.N D.a) (profileModelMass D.profile D.N D.a) D.a D.t Ψ
public noncomputable def farError (D : JetStateFarData m B) (K : ℕ) (Cerr : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal D.prefactor *
    (2+((Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞)) *
    ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*D.originalMeasure univ
end JetStateFarData
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def envelope (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  jetStateEnvelope (m+1) K L 1 P.list P.list P.Q P.ρ (fun t => P.profile (t/P.N))
    P.N P.σ P.J P.i P.masks P.Z
    (P.ρ.restrict (P.Q.descendant P.X).carrier) (P.ρ.restrict (P.Q.descendant P.Y).carrier)
    (profileModelMass P.profile P.N P.a) (profileModelMass P.profile P.N P.a) P.a P.t Ψ
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m : ℕ}
public noncomputable def sliceCoordinates (V : Submodule ℝ (Space d))
    (hm : Module.finrank ℝ V = m) : V ≃ₗᵢ[ℝ] Space m :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr hm)).repr
public noncomputable def slicePointCoordinates (V : Submodule ℝ (Space d))
    (hm : Module.finrank ℝ V = m) (x : Space d) : Space m :=
  sliceCoordinates V hm (V.orthogonalProjectionOnto x)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}
public def coordinateSlabBox (c : Space (n+1)) (r ρ : ℝ) : Set (Space (n+1)) :=
  {x | |x 0| ≤ r ∧ ∀ i : Fin n, |x i.succ-c i.succ| ≤ ρ}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}
public noncomputable def gaussianLocalBandConstant (n : ℕ) (ρ : ℝ) : ℝ :=
  gaussianVolumeNormalization (n+1)*
    Real.exp (-(1/2:ℝ)*(1+(n+1:ℝ)*(2*ρ))^2)*2*(2*ρ)^n
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
public def gaussianRowNeighborhood (B : Fin h → Space (n+1)) (ε : ℝ) :
    Set (Fin h → Space (n+1)) := {A | ∀ i, ‖A i-B i‖ ≤ ε}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianPointSliceMeasure (μ : Measure (Space d))
    (A : Fin h → Space d) (z : Space h) (r : ℝ) : Measure (Space d) :=
  ENNReal.ofReal (r^(-(h:ℝ))) • μ.restrict (gaussianPointBand A z r)
public noncomputable def gaussianPointMass (μ : Measure (Space d)) (r : ℝ)
    (p : (Fin h → Space d) × Space h) : ℝ≥0∞ :=
  ENNReal.ofReal (r^(-(h:ℝ)))*μ (gaussianPointBand p.1 p.2 r)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianPointCloseMass (μ : Measure (Space d))
    (p : (Fin h → Space d) × Space h) (r ρ : ℝ) : ℝ≥0∞ :=
  (μ.prod μ) ({z | dist z.1 z.2 < ρ} ∩
    ((gaussianPointBand p.1 p.2 r) ×ˢ (gaussianPointBand p.1 p.2 r)))
public instance gaussianPointSliceMeasure_finite (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (A : Fin h → Space d) (z : Space h) (r : ℝ) : IsFiniteMeasure (gaussianPointSliceMeasure μ A z r) := by
  refine ⟨?_⟩
  change ENNReal.ofReal (r^(-(h:ℝ)))*(μ.restrict (gaussianPointBand A z r)) univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {d h : ℕ}
public noncomputable def frameLinearMap (v : Fin h → Space d) : Space h →ₗ[ℝ] Space d :=
  (EuclideanSpace.basisFun (Fin h) ℝ).toBasis.constr ℝ v
@[simp] theorem frameLinearMap_basis (v : Fin h → Space d) (i : Fin h) :
    frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ i) = v i :=
  (EuclideanSpace.basisFun (Fin h) ℝ).toBasis.constr_basis ℝ v i
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
public noncomputable def planarSlope (w : Space 2) : ℝ := w 1 / w 0
public noncomputable def planarIntercept (w x : Space 2) : ℝ := x 1-planarSlope w*x 0
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
public noncomputable def slopeVector (m : ℝ) : Space 2 := WithLp.toLp 2 ![1,m]
@[simp] theorem slopeVector_zero (m : ℝ) : slopeVector m 0 = 1 := rfl
@[simp] theorem slopeVector_one (m : ℝ) : slopeVector m 1 = m := rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem graph_nonstationary_ratio_bound {R c₀ σ a p v L : ℝ}
    (hR : 1 ≤ R) (hc₀ : 0 < c₀) (hσ : 0 ≤ σ)
    (hh : p-a ≤ v-p+2*σ) (hL : L ≤ v-p+2*σ) (hq : 10*σ ≤ v-p) :
    (1 + R^σ * max 1 (R^(L-50*σ)) +
        (min c₀ (R^(a-p+10*σ)))⁻¹ + R^(-a) / R^(-p+30*σ)) /
      (R^v * R^(-p+30*σ)) ≤ (4+c₀⁻¹) * R^(-26*σ) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let t := R^(v-p+4*σ)
  have ht : 1 ≤ t := Real.one_le_rpow hR (by linarith)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h₁ : R^σ ≤ t := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h₂ : R^σ * R^(L-50*σ) ≤ t := by
    rw [← Real.rpow_add hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hsymbol : R^σ * max 1 (R^(L-50*σ)) ≤ t := by
    by_cases hx : 1 ≤ R^(L-50*σ)
    · simpa only [max_eq_right hx] using h₂
    · simpa only [max_eq_left (le_of_not_ge hx), mul_one] using h₁
  have hcInv : 0 ≤ c₀⁻¹ := inv_nonneg.mpr hc₀.le
  have hcap : (min c₀ (R^(a-p+10*σ)))⁻¹ ≤ c₀⁻¹ * t + t := by
    by_cases hc : c₀ ≤ R^(a-p+10*σ)
    · rw [min_eq_left hc]
      have hmul := mul_le_mul_of_nonneg_left ht hcInv
      linarith
    · rw [min_eq_right (le_of_not_ge hc), ← Real.rpow_neg hR0.le]
      have hpower : R^(-(a-p+10*σ)) ≤ t :=
        Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      have hmul := mul_nonneg hcInv ht0
      linarith
  have hspatial : R^(-a) / R^(-p+30*σ) ≤ t := by
    rw [← Real.rpow_sub hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hnum : 1 + R^σ * max 1 (R^(L-50*σ)) +
      (min c₀ (R^(a-p+10*σ)))⁻¹ + R^(-a) / R^(-p+30*σ) ≤ (4+c₀⁻¹)*t := by
    nlinarith
  have hden : R^v * R^(-p+30*σ) = R^(v-p+30*σ) := by
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  apply (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
  dsimp only [t]
  rw [hden, mul_div_assoc, ← Real.rpow_sub hR0]
  congr 2
  ring
theorem graph_radial_oscillation_size {R σ p v : ℝ} (hR : 1 ≤ R)
    (hq : 10*σ ≤ v-p) : R^(40*σ) ≤ R^v * R^(-p+30*σ) := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem graph_cap_replacement_scale {R σ C a p δ : ℝ}
    (hR : 1 ≤ R) (hσ : 0 ≤ σ) (hC : 0 ≤ C) (_hδ : 0 ≤ δ)
    (hcap : δ ≤ R^(a-p+10*σ)) :
    2*C*R^(-p)+8*δ*(C*R^(-a)) ≤ 10*C*R^(-p+10*σ) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hfirst : R^(-p) ≤ R^(-p+10*σ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hsecond : δ*R^(-a) ≤ R^(-p+10*σ) := by
    apply (mul_le_mul_of_nonneg_right hcap (by positivity)).trans_eq
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have h₁ := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hsecond (show 0 ≤ 8*C by positivity)
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def graphDerivativeScale (R σ a p L c₀ C : ℝ) : ℝ :=
  C * (1 + R^σ * max 1 (R^(L-50*σ)) +
    (min c₀ (R^(a-p+10*σ)))⁻¹ + R^(-a)/R^(-p+30*σ))
theorem graph_scale_data (d : ℕ) {R σ a p v L c₀ C frequency : ℝ}
    (hR : 1 ≤ R) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt d ≤ C)
    (hh : p-a ≤ v-p+2*σ) (hL : L ≤ v-p+2*σ) (hq : 10*σ ≤ v-p)
    (hfrequency : (2 : ℝ)^frequency = R^v)
    (hlarge : 40*Real.sqrt d ≤ R^(20*σ)) (hlargeπ : 4*Real.pi ≤ R^(20*σ)) :
    let δ := min c₀ (R^(a-p+10*σ))
    let τ := R^(-p+30*σ)
    let D := graphDerivativeScale R σ a p L c₀ C
    0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ ∧ 1 ≤ D ∧ δ⁻¹ ≤ D ∧
      Real.sqrt d*R^(-a) ≤ (τ/4)*D ∧
      2*Real.sqrt d*R^(-p)+8*δ*(Real.sqrt d*R^(-a)) ≤ τ/4 ∧
      4*Real.pi*R^(20*σ) ≤ (2 : ℝ)^frequency*τ ∧
      16*D/((2 : ℝ)^frequency*τ) ≤ (16*C*(4+c₀⁻¹))*R^(-(26*σ)) := by
  let δ := min c₀ (R^(a-p+10*σ))
  let τ := R^(-p+30*σ)
  let S := 1 + R^σ * max 1 (R^(L-50*σ)) + δ⁻¹ + R^(-a)/τ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hδ : 0 < δ := lt_min hc₀ (Real.rpow_pos_of_pos hR0 _)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hR0 _
  have hδsmall : δ ≤ 1/2 := (min_le_left _ _).trans hcsmall
  have hs₁ : 0 ≤ R^σ * max 1 (R^(L-50*σ)) := by positivity
  have hs₂ : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
  have hs₃ : 0 ≤ R^(-a)/τ := by positivity
  have hSone : 1 ≤ S := by dsimp [S]; linarith
  have hSδ : δ⁻¹ ≤ S := by dsimp [S]; linarith
  have hSsp : R^(-a)/τ ≤ S := by dsimp [S]; linarith
  have hCS : S ≤ C*S := by nlinarith
  have hDone : 1 ≤ graphDerivativeScale R σ a p L c₀ C := hSone.trans hCS
  have hDδ : δ⁻¹ ≤ graphDerivativeScale R σ a p L c₀ C := hSδ.trans hCS
  have hsp : 4*Real.sqrt d*(R^(-a)/τ) ≤ graphDerivativeScale R σ a p L c₀ C := by
    calc
      _ ≤ C*(R^(-a)/τ) := mul_le_mul_of_nonneg_right hCdim (by positivity)
      _ ≤ C*S := mul_le_mul_of_nonneg_left hSsp (zero_le_one.trans hC)
  have hnorm : Real.sqrt d*R^(-a) ≤ (τ/4)*graphDerivativeScale R σ a p L c₀ C := by
    calc
      _ = (τ/4)*(4*Real.sqrt d*(R^(-a)/τ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsp (by positivity)
  have herr : 2*Real.sqrt d*R^(-p)+8*δ*(Real.sqrt d*R^(-a)) ≤ τ/4 := by
    have he := graph_cap_replacement_scale hR hσ.le (Real.sqrt_nonneg (d : ℝ)) hδ.le (min_le_right _ _)
    have hl := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ R^(-p+10*σ) by positivity)
    have hp : R^(20*σ)*R^(-p+10*σ) = τ := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    rw [hp] at hl
    nlinarith
  have hfreq : 4*Real.pi*R^(20*σ) ≤ (2 : ℝ)^frequency*τ := by
    rw [hfrequency]
    have hp : R^(20*σ)*R^(20*σ) = R^(40*σ) := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    calc
      _ ≤ R^(20*σ)*R^(20*σ) := mul_le_mul_of_nonneg_right hlargeπ (by positivity)
      _ = R^(40*σ) := hp
      _ ≤ _ := graph_radial_oscillation_size hR hq
  have hratio : 16*graphDerivativeScale R σ a p L c₀ C / ((2 : ℝ)^frequency*τ) ≤
      (16*C*(4+c₀⁻¹))*R^(-(26*σ)) := by
    rw [hfrequency]
    have hb := graph_nonstationary_ratio_bound hR hc₀ hσ.le hh hL hq
    calc
      _ = (16*C) * (S/(R^v*τ)) := by dsimp [graphDerivativeScale,S,δ,τ]; ring
      _ ≤ (16*C)*((4+c₀⁻¹)*R^(-(26*σ))) :=
        mul_le_mul_of_nonneg_left (by simpa only [S,δ,τ,neg_mul] using hb) (by positivity)
      _ = _ := by ring
  exact ⟨hδ,hδsmall,hτ,hDone,hDδ,hnorm,herr,hfreq,hratio⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def policyGraphRadius (N a p : ℕ) (σ c₀ : ℝ) : ℝ :=
  min c₀ ((2:ℝ)^((a:ℝ)-p+10*σ*N))
public noncomputable def policyGraphWidth (N p : ℕ) (σ : ℝ) : ℝ :=
  (2:ℝ)^(-(p:ℝ)+30*σ*N)
public noncomputable def policyGraphScale (N a p L : ℕ) (σ c₀ C : ℝ) : ℝ :=
  graphDerivativeScale 2 (σ*N) a p L c₀ C
 theorem descriptor_graph_scale_identity (N L : ℕ) (σ : ℝ) :
    descriptorDerivativeScale N σ L =
      (2:ℝ)^(σ*N)*max 1 ((2:ℝ)^((L:ℝ)-50*σ*N)) := by
  unfold descriptorDerivativeScale
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N σ,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (-50*σ),
    ← Real.rpow_natCast (2:ℝ) L,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2 <;> ring_nf
 theorem policy_graph_scale_data (d : ℕ) {N a p t L : ℕ} {σ c₀ C : ℝ}
    (hN : 0 < N) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt d ≤ C)
    (hh : (p:ℝ)-a ≤ (t:ℝ)-p+2*σ*N)
    (hL : (L:ℝ) ≤ (t:ℝ)-p+2*σ*N)
    (hq : 10*σ*N ≤ (t:ℝ)-p)
    (hlarge : 40*Real.sqrt d ≤ ((2:ℝ)^N)^(20*σ))
    (hlargeπ : 4*Real.pi ≤ ((2:ℝ)^N)^(20*σ)) :
    0 < policyGraphRadius N a p σ c₀ ∧ policyGraphRadius N a p σ c₀ ≤ 1/2 ∧
    0 < policyGraphWidth N p σ ∧ 1 ≤ policyGraphScale N a p L σ c₀ C ∧
    (policyGraphRadius N a p σ c₀)⁻¹ ≤ policyGraphScale N a p L σ c₀ C ∧
    Real.sqrt d*(2:ℝ)^(-(a:ℝ)) ≤
      (policyGraphWidth N p σ/4)*policyGraphScale N a p L σ c₀ C ∧
    2*Real.sqrt d*(2:ℝ)^(-(p:ℝ))+
      8*policyGraphRadius N a p σ c₀*(Real.sqrt d*(2:ℝ)^(-(a:ℝ))) ≤
        policyGraphWidth N p σ/4 ∧
    4*Real.pi*((2:ℝ)^N)^(20*σ) ≤ (2:ℝ)^t*policyGraphWidth N p σ ∧
    16*policyGraphScale N a p L σ c₀ C/((2:ℝ)^t*policyGraphWidth N p σ) ≤
      (16*C*(4+c₀⁻¹))*((2:ℝ)^N)^(-26*σ) := by
  have hpow (r : ℝ) : ((2:ℝ)^N)^r = (2:ℝ)^(r*N) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N r]
    congr 1
    ring
  have he := graph_scale_data d (R := 2) (σ := σ*N) (a := a) (p := p) (v := t)
    (L := L) (frequency := t) (by norm_num)
    (mul_pos hσ (Nat.cast_pos.mpr hN)) hc₀ hcsmall hC hCdim
    (by nlinarith) (by nlinarith) (by nlinarith) rfl
    (by simpa only [hpow,mul_assoc] using hlarge)
    (by simpa only [hpow,mul_assoc] using hlargeπ)
  simpa only [policyGraphRadius,policyGraphWidth,policyGraphScale,hpow,mul_assoc,
    Real.rpow_natCast,neg_mul] using he
 theorem policy_graph_symbol_scale {N a p L : ℕ} {σ c₀ C E : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hE : E ≤ descriptorDerivativeScale N σ L) :
    1+E ≤ policyGraphScale N a p L σ c₀ C := by
  have hE' : E ≤ (2:ℝ)^(σ*N)*max 1 ((2:ℝ)^((L:ℝ)-50*(σ*N))) := by
    simpa only [descriptor_graph_scale_identity,mul_assoc] using hE
  have hi : 0 ≤ (min c₀ ((2:ℝ)^((a:ℝ)-p+10*(σ*N))))⁻¹ :=
    inv_nonneg.mpr (le_min hc₀.le (by positivity))
  have hr : 0 ≤ (2:ℝ)^(-(a:ℝ))/(2:ℝ)^(-(p:ℝ)+30*(σ*N)) := by positivity
  let S := 1+(2:ℝ)^(σ*N)*max 1 ((2:ℝ)^((L:ℝ)-50*(σ*N)))+
    (min c₀ ((2:ℝ)^((a:ℝ)-p+10*(σ*N))))⁻¹+
    (2:ℝ)^(-(a:ℝ))/(2:ℝ)^(-(p:ℝ)+30*(σ*N))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hfirst : 1+E ≤ S := by dsimp [S]; linarith
  exact hfirst.trans (le_mul_of_one_le_left hS hC)
 theorem policyGraphWidth_eq (N p : ℕ) (σ : ℝ) :
    policyGraphWidth N p σ = (1/(2:ℝ)^p)*((2:ℝ)^N)^(30*σ) := by
  unfold policyGraphWidth
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (30*σ)]
  congr 2
  ring
 theorem policyGraphRadius_le (N a p : ℕ) (σ c₀ : ℝ) :
    policyGraphRadius N a p σ c₀ ≤ ((2:ℝ)^a/(2:ℝ)^p)*((2:ℝ)^N)^(10*σ) := by
  apply (min_le_right _ _).trans_eq
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_natCast,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (10*σ)]
  congr 2
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor policyDescriptorList remainingPolicyDescriptors)
variable {d : ℕ}
public def descriptorListGood (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor) :
    Set (Space d × Sphere d) :=
  {z | ∀ b ∈ B, z ∈ descriptorEndpointGood Q ρ m N σ J i b}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped SchwartzMap
public structure JetStateGraphData (n k : ℕ) (α B : ℝ) where
  Q : DyadicCube (n+2)
  unit : Q.side = 1
  ρ : Measure (Space (n+2))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  regular : Regularization.RegularizedProfileData Q ρ N s lam profile
  N_pos : 0 < N
  a : ℕ
  p : ℕ
  g : ℕ
  ap : a ≤ p
  pN : p ≤ N
  ag : a ≤ g
  gp : g ≤ p
  σ : ℝ
  σ_nonneg : 0 ≤ σ
  gap : (g:ℝ)-a ≤ 2*σ*N
  X : List (Fin (n+2) → Bool)
  Y : List (Fin (n+2) → Bool)
  X_length : X.length = a
  Y_length : Y.length = a
  v : ℝ
  τ : ℝ
  δ : ℝ
  capBound : ℝ
  Dq : ℝ
  Dmask : ℝ
  Dsymbol : ℝ
  Dgraph : ℝ
  τ_pos : 0 < τ
  δ_pos : 0 < δ
  δ_small : δ ≤ 1/2
  capBound_nonneg : 0 ≤ capBound
  Dq_nonneg : 0 ≤ Dq
  Dmask_one : 1 ≤ Dmask
  Dsymbol_one : 1 ≤ Dsymbol
  Dgraph_one : 1 ≤ Dgraph
  symbol_scale : Dq+Dsymbol ≤ Dgraph
  cap_scale : δ⁻¹ ≤ Dgraph
  endpoint_scale : Real.sqrt (n+2 : ℕ)*(Q.descendant X).side ≤ (τ/4)*Dgraph
  phase_error : 2*Real.sqrt (n+2 : ℕ)*((Q.descendant X).side/(2:ℝ)^(p-a))+
    8*δ*(Real.sqrt (n+2 : ℕ)*(Q.descendant X).side) ≤ τ/4
  frequency : 4*Real.pi*((2:ℝ)^N)^α ≤ (2:ℝ)^v*τ
  test_scale : 4*τ*((2:ℝ)^(p-a)/(Q.descendant X).side) ≤
    (⌈4*((2:ℝ)^N)^(30*σ)⌉₊:ℝ)
  F : Finset PolicyDescriptor
  masks : PolicyDescriptor → Finset (Sphere (n+2))
  J : ℕ
  i : ℕ
  separated : ∀ b ∈ F, ∀ w ∈ masks b, ∀ z ∈ masks b, w ≠ z →
    descriptorMaskRadius N σ b/2 ≤ dist w z
  mask_scale : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask
  list_scale : (F.card:ℝ)*B*Dmask ≤ Dsymbol
  parallel : PolicyDescriptor.parallel g p ∈ F
  left_width : 2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q.descendant X).side/(2:ℝ)^(g-a))) ≤
    angularTestWidth N σ J (i+1) p
  right_width : 2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q.descendant Y).side/(2:ℝ)^(g-a))) ≤
    angularTestWidth N σ J (i+1) p
  caps : Finset (Sphere (n+2))
  partition : Sphere (n+2) → Sphere (n+2) → ℝ
  cap_control : ∀ w ∈ caps, ChartCapControl k (partition w) (w : Space (n+2)) δ capBound
  cap_nonneg : ∀ w ∈ caps, ∀ z, 0 ≤ partition w z
  partition_one : ∀ z, ∑ w ∈ caps, partition w z = 1
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public noncomputable def coefficient (G : JetStateGraphData n k α B) : ℝ :=
  2*11^(n+2)*((2:ℝ)^G.N)^(
    -(profileExcess (d := n+2) G.profile G.N G.p-profileExcess (d := n+2) G.profile G.N G.a)-
    (profileExcess (d := n+2) G.profile G.N G.p-profileExcess (d := n+2) G.profile G.N G.a)+
    PlanarFalconer.height (profileExcess (d := n+2) G.profile G.N) G.a G.p+
    (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*G.σ+4*(((n+2:ℕ):ℝ)+1)*G.lam)
public noncomputable def error (G : JetStateGraphData n k α B) (H C W T : ℝ) : ℝ :=
  (2:ℝ)^(((n+2:ℕ):ℝ)*(G.v-G.a)) *
    ((profileModelMass G.profile G.N G.p/profileModelMass G.profile G.N G.a)*
      (profileModelMass G.profile G.N G.p/profileModelMass G.profile G.N G.a))^2 *
    capGraphError (n+2) k H C W ((2:ℝ)^G.N) T
      (profileModelMass G.profile G.N G.p) (profileModelMass G.profile G.N G.p)
      G.capBound 1 G.Dgraph G.v G.τ G.caps.card
      ((G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
        (G.Q.descendant G.Y).occupiedPaths G.ρ (G.p-G.a)).card
public noncomputable abbrev symbol (G : JetStateGraphData n k α B) {K : ℕ}
    (f : DescriptorJetSymbol n K k G.F G.Dq) (A : ℝ) :=
  f.value G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
public noncomputable def childMaximum (G : JetStateGraphData n k α B) (K : ℕ) (A : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  childJetStateMaximum n K k G.Dq (G.F.filter (fun b => G.p < descriptorAnchor b))
    G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
    G.X G.Y (G.p-G.a) (profileModelMass G.profile G.N G.p) G.p G.v Ψ
end JetStateGraphData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def graphCoefficient (P : PolicyJetData m) (p : ℕ) : ℝ :=
  2*11^(m+3)*((2:ℝ)^P.N)^(
    -(profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)-
    (profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)+
    PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
    (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*P.σ+4*(((m+3:ℕ):ℝ)+1)*P.lam)
public noncomputable def graphChild (P : PolicyJetData m) (K L p : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  childJetStateMaximum (m+1) K L 1
    (P.list.filter (fun b => p < descriptorAnchor b))
    P.Q P.ρ (fun t => P.profile (t/P.N)) P.N P.σ P.J P.i P.masks P.Z
    P.X P.Y (p-P.a) (profileModelMass P.profile P.N p) p P.t Ψ
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def nearBound (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
      profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
      childJetStateMaximum (m+1) K L 1
        (P.list.filter (fun b => P.splitDepth < PlanarFalconer.descriptorAnchor b))
        P.Q P.ρ (fun t => P.profile (t/P.N)) P.N P.σ P.J P.i P.masks P.Z
        P.X P.Y (P.splitDepth-P.a) (profileModelMass P.profile P.N P.splitDepth) P.splitDepth P.t Ψ)
public noncomputable def collisionTerm (P : PolicyJetData m) (w₀ : Sphere (m+3))
    (C : ℝ) (b : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
      profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam))*
    (PlanarFalconer.binKernelConstant*farCollisionMaximum w₀ P.Q P.ρ
      (fun t => P.profile (t/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a))
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def dimensionalBranchReserve (d : ℕ) (lam σ : ℝ) : ℝ := ((d:ℝ)+1)*(lam+σ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
public def child (P : PolicyJetData m) (p : ℕ) (hap : P.a ≤ p)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
      (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a)) : PolicyJetData m where
  Q := P.Q
  unit := P.unit
  ρ := P.ρ
  profile := P.profile
  N := P.N
  s := P.s
  lam := P.lam
  regular := P.regular
  N_pos := P.N_pos
  σ := P.σ
  J := P.J
  i := P.i
  q := P.q
  q_pos := P.q_pos
  policy := P.policy
  a₀ := P.a₀
  t₀ := P.t₀
  a := p
  t := P.t
  base_left := P.base_left.trans hap
  base_right := P.base_right
  base_N := P.base_N
  X := P.X++row.1
  Y := P.Y++row.2
  X_length := by
    rw [List.length_append,P.X_length]
    have hh := (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hrow).1).1
    omega
  Y_length := by
    rw [List.length_append,P.Y_length]
    have hh := (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hrow).2).1
    omega
  masks := P.masks
  separated := fun b hb => P.separated b
    (PlanarFalconer.remainingPolicyDescriptors_mono P.policy P.N P.q P.a₀ P.t₀ hap hb)
  Z := P.Z
  Z_pos := P.Z_pos
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def directWeight (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ) : ℝ :=
  ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N p-
    profileExcess (d := m+3) P.profile P.N P.a)+
    PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
    4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor policyDepth)
theorem policy_prefix_graph_scales {m : ℕ} (P : PolicyJetData m)
    (hσ : 0 < P.σ) (hleft : P.a₀ = P.a)
    (hwide : P.a+100*P.q < P.t₀) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N)
    (hprefix : 2*policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀) :
    let p := policyDepth P.policy P.N P.q P.a P.t₀
    P.a < p ∧ p < P.t ∧ p ≤ P.N ∧ PolicyDescriptor.parallel P.a p ∈ P.list ∧
      (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N ∧
      (P.longest:ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N ∧
      10*P.σ*P.N ≤ (P.t:ℝ)-p := by
  let p := policyDepth P.policy P.N P.q P.a P.t₀
  have hg := PlanarFalconer.prefix_policy_geometry P.policy P.q_pos P.base_N hwide hprefix
  have hap : P.a < p := hg.1
  have hpN : p ≤ P.N := hg.2.1.trans P.base_N
  have hpref : 2*(p:ℝ) ≤ (P.a:ℝ)+P.t₀ := by exact_mod_cast hprefix
  have hwideR : (P.a:ℝ)+100*P.q < P.t₀ := by exact_mod_cast hwide
  have hσN : 0 < P.σ*(P.N:ℝ) := mul_pos hσ (Nat.cast_pos.mpr P.N_pos)
  have hfreq : 10*P.σ*P.N < (P.t:ℝ)-p := by nlinarith
  have hpt : p < P.t := by
    have hh : (p:ℝ) < P.t := by nlinarith
    exact_mod_cast hh
  have hlong : P.longest ≤ (P.t₀-P.a)/2 := by
    apply Finset.sup_le
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).1
    rw [hleft] at hb'
    exact PlanarFalconer.policyDescriptor_length_le_half P.policy P.q_pos hb'
  have hlongR : 2*(P.longest:ℝ) ≤ (P.t₀:ℝ)-P.a := by
    have hh : P.a+2*P.longest ≤ P.t₀ := by omega
    have hhR : (P.a:ℝ)+2*P.longest ≤ P.t₀ := by exact_mod_cast hh
    linarith
  refine ⟨hap,hpt,hpN,?_,by nlinarith,by nlinarith,hfreq.le⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_,hap⟩
  simpa only [hleft] using hg.2.2.2.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public structure GraphGeometry (P : PolicyJetData m) where
  p : ℕ
  g : ℕ
  ap : P.a ≤ p
  pN : p ≤ P.N
  ag : P.a ≤ g
  gp : g ≤ p
  gap : (g:ℝ)-P.a ≤ P.σ*P.N
  depth : (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N
  length : (P.longest:ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N
  frequency : 10*P.σ*P.N ≤ (P.t:ℝ)-p
  parallel : PolicyDescriptor.parallel g p ∈ P.list
public def directGeometry (P : PolicyJetData m) (d : PolicyDescriptor)
    (hd : PlanarFalconer.DirectPolicyWitness P.policy P.N P.q P.a₀ P.t₀ P.a P.t P.σ d) :
    P.GraphGeometry where
  p := descriptorAnchor d
  g := max P.a (descriptorAnchor d-descriptorLength d)
  ap := hd.anchor_gt.le
  pN := hd.anchor_lt.le.trans (P.base_right.trans P.base_N)
  ag := le_max_left _ _
  gp := hd.g_lt.le
  gap := hd.g_slack
  depth := by simpa only [Nat.cast_sub hd.anchor_gt.le] using hd.depth_scale
  length := by simpa only [longest,list,hd.maximal] using hd.length_scale
  frequency := hd.frequency_slack
  parallel := hd.companion
public noncomputable def prefixGeometry (P : PolicyJetData m) (hσ : 0 < P.σ) (hleft : P.a₀ = P.a)
    (hwide : P.a+100*P.q < P.t₀) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N)
    (hprefix : 2*PlanarFalconer.policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀) :
    P.GraphGeometry := by
  have hs := policy_prefix_graph_scales P hσ hleft hwide hq hhigh hprefix
  exact {
    p := PlanarFalconer.policyDepth P.policy P.N P.q P.a P.t₀
    g := P.a
    ap := hs.1.le
    pN := hs.2.2.1
    ag := le_rfl
    gp := hs.1.le
    gap := by simpa only [sub_self] using mul_nonneg hσ.le (Nat.cast_nonneg P.N)
    depth := hs.2.2.2.2.1
    length := hs.2.2.2.2.2.1
    frequency := hs.2.2.2.2.2.2
    parallel := hs.2.2.2.1 }
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def graphDataAt (P : PolicyJetData m) (k : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hσ : 0 < P.σ) (hJ : 0 < P.J) (hi : P.i+1 ≤ P.J)
    (hNlist : Classical.choose (eventual_descriptor_list_scale 3 hB hσ) ≤ P.N)
    (hNwidth : Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ) ≤ P.N)
    (geometry : P.GraphGeometry)
    (c₀ C H : ℝ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt (m+3:ℕ) ≤ C) (hH : 0 ≤ H)
    (hlarge : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (hlargeπ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (S : Finset (Sphere (m+3))) (η : Sphere (m+3) → Sphere (m+3) → ℝ)
    (hcontrol : ∀ w ∈ S, ChartCapControl k (η w) (w : Space (m+3))
      (policyGraphRadius P.N P.a geometry.p P.σ c₀) H)
    (hnonneg : ∀ w ∈ S, ∀ z, 0 ≤ η w z) (hone : ∀ z, ∑ w ∈ S, η w z = 1) :
    JetStateGraphData (m+1) k (20*P.σ) B := by
  let p := geometry.p
  let g := geometry.g
  let δ := policyGraphRadius P.N P.a p P.σ c₀
  let τ := policyGraphWidth P.N p P.σ
  let E := descriptorListScale B P.N P.σ P.longest P.list
  let Dsymbol := max 1 E
  let Dgraph := policyGraphScale P.N P.a p P.longest P.σ c₀ C
  have hap : P.a ≤ p := geometry.ap
  have hpN : p ≤ P.N := geometry.pN
  have hag : P.a ≤ g := geometry.ag
  have hgp : g ≤ p := geometry.gp
  have hdepth : (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N := geometry.depth
  have hlength : (P.longest:ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N := geometry.length
  have hscale :=
    policy_graph_scale_data (m+3) P.N_pos hσ hc₀ hcsmall hC hCdim
      hdepth hlength geometry.frequency hlarge hlargeπ
  have hδ := hscale.1
  have hδsmall := hscale.2.1
  have hτ := hscale.2.2.1
  have hDgraph := hscale.2.2.2.1
  have hcap := hscale.2.2.2.2.1
  have hendpoint := hscale.2.2.2.2.2.1
  have hphase := hscale.2.2.2.2.2.2.1
  have hfreq := hscale.2.2.2.2.2.2.2.1
  have hlist := (Classical.choose_spec (eventual_descriptor_list_scale 3 hB hσ))
    P.N hNlist P.longest P.list P.list_card
  have hE : E ≤ descriptorDerivativeScale P.N P.σ P.longest := by
    have hh := hlist.2
    have he : 0 ≤ E := by dsimp [E,descriptorListScale]; positivity
    linarith
  have hsymbol : Dsymbol ≤ descriptorDerivativeScale P.N P.σ P.longest :=
    max_le (by linarith [hlist.1]) hE
  have hsymbolGraph : 1+Dsymbol ≤ Dgraph := policy_graph_symbol_scale hC hc₀ hsymbol
  have hside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side = (2:ℝ)^(-(P.a:ℝ)) := by
    rw [P.Q.descendant_side,P.unit,hZ,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div]
  have hsmallside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side/(2:ℝ)^(g-P.a) = 1/(2:ℝ)^g := by
    rw [descendant_common_band_scale P.Q P.unit Z hZ hag,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  have hwidth : 2*τ+2*δ*(Real.sqrt (m+3:ℕ)*(1/(2:ℝ)^g)) ≤
      angularTestWidth P.N P.σ P.J (P.i+1) p := by
    have hh := (Classical.choose_spec (uniform_graph_parallel_width (m+3) hσ hJ))
      P.N hNwidth P.a g p (P.i+1) hag hi δ hδ.le
      (policyGraphRadius_le P.N P.a p P.σ c₀)
    simpa only [τ,policyGraphWidth_eq] using hh
  refine {
    Q := P.Q, unit := P.unit, ρ := P.ρ, profile := P.profile, N := P.N,
    s := P.s, lam := P.lam, regular := P.regular, N_pos := P.N_pos,
    a := P.a, p := p, g := g, ap := hap, pN := hpN, ag := hag, gp := hgp,
    σ := P.σ, σ_nonneg := hσ.le, gap := ?_, X := P.X, Y := P.Y,
    X_length := P.X_length, Y_length := P.Y_length, v := P.t,
    τ := τ, δ := δ, capBound := H, Dq := 1,
    Dmask := 8*max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)),
    Dsymbol := Dsymbol, Dgraph := Dgraph,
    τ_pos := hτ, δ_pos := hδ, δ_small := hδsmall, capBound_nonneg := hH,
    Dq_nonneg := by norm_num, Dmask_one := ?_, Dsymbol_one := le_max_left _ _,
    Dgraph_one := hDgraph, symbol_scale := hsymbolGraph, cap_scale := hcap,
    endpoint_scale := ?_, phase_error := ?_,
    frequency := by simpa only [τ,Real.rpow_natCast] using hfreq, test_scale := ?_,
    F := P.list, masks := P.masks, J := P.J, i := P.i, separated := P.separated,
    mask_scale := ?_, list_scale := le_max_right _ _, parallel := geometry.parallel,
    left_width := ?_, right_width := ?_, caps := S, partition := η,
    cap_control := hcontrol, cap_nonneg := hnonneg, partition_one := hone }
  · have hh := geometry.gap
    dsimp only [g,p]
    linarith [mul_nonneg hσ.le (Nat.cast_nonneg P.N)]
  · have hh : 1 ≤ max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)) := le_max_left _ _
    linarith
  · simpa only [hside P.X P.X_length] using hendpoint
  · rw [descendant_common_band_scale P.Q P.unit P.X P.X_length hap,
      hside P.X P.X_length]
    simpa only [δ,τ] using hphase
  · have htau : 4*τ*((2:ℝ)^(p-P.a)/(P.Q.descendant P.X).side) =
        4*((2:ℝ)^P.N)^(30*P.σ) := by
      dsimp only [τ]
      rw [P.Q.descendant_side,P.unit,P.X_length,policyGraphWidth_eq]
      have hp : (2:ℝ)^P.a*(2:ℝ)^(p-P.a) = (2:ℝ)^p := by
        rw [← pow_add,Nat.add_sub_of_le hap]
      rw [← hp]
      field_simp
    rw [htau]
    exact Nat.le_ceil _
  · intro b hb
    exact descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)
  · simpa only [hsmallside P.X P.X_length] using hwidth
  · simpa only [hsmallside P.Y P.Y_length] using hwidth
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (policyDepth)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def suffixWeight (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ) : ℝ :=
  ((2:ℝ)^P.N)^(Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N
    (((m+3:ℕ):ℝ)/2) p P.t+4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def farWeight (P : PolicyJetData m) (b : ℕ) (lam σ ε : ℝ) : ℝ :=
  ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
    profileExcess (d := m+3) P.profile P.N P.a)+
    4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε)
public noncomputable def collisionCoefficient (P : PolicyJetData m) (K : ℕ) (B C : ℝ) (b : ℕ) : ℝ :=
  C*(B^K*P.Z⁻¹)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    PlanarFalconer.binKernelConstant.toReal*
    ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
      profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent branchCost descriptorAnchor)
namespace PolicyJetData
variable {m : ℕ}
public def branchState (P : PolicyJetData m) : BranchState := .H P.a₀ P.t₀ P.a P.t P.i
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent branchCost policyDepth)
namespace PolicyJetData
variable {m : ℕ}
public def positiveBranchState (P : PolicyJetData m) : BranchState := .D P.a P.t P.i
public def onCells (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (X Y : List (Fin (m+3) → Bool)) (hX : X.length = a) (hY : Y.length = a) : PolicyJetData m :=
  { P with
    a := a, X := X, Y := Y, X_length := hX, Y_length := hY,
    base_left := P.base_left.trans ha,
    separated := fun b hb => P.separated b
      (PlanarFalconer.remainingPolicyDescriptors_mono P.policy P.N P.q P.a₀ P.t₀ ha hb) }
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
private theorem partner_lengths (P : PolicyJetData m) (a : ℕ)
    (U : List (Fin (m+3) → Bool)) (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) :
    row.1.length = a-P.a ∧ row.2.length = a-P.a := by
  have hp := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
  exact ⟨(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp.1).1,
    (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp.2).1⟩
public def farPositiveSuccessor (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) : PolicyJetData m :=
  (P.onCells a ha (U++row.1) (U++row.2)
    (by rw [List.length_append,hU,(partner_lengths P a U row hr).1]; omega)
    (by rw [List.length_append,hU,(partner_lengths P a U row hr).2]; omega)).positiveSuccessor
      P.t P.base_right (P.i+1)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (policyDepth)
public def PolicyGraphBound (m K L J : ℕ) (lam σ ε T Z : ℝ) (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ → P.J = J → P.Z = Z → N₀ ≤ P.N →
    P.i+1 ≤ P.J → ∀ geometry : P.GraphGeometry, ∀ M : ℝ, 0 ≤ M →
    (∀ row, ∀ hrow : row ∈
      (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
      P.directWeight geometry.p lam σ ε *
        (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M) →
    P.envelope K L Ψ ≤ M+((2:ℝ)^P.N)^(-T)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public structure PolicyContext (m : ℕ) where
  Q : DyadicCube (m+3)
  ρ : Measure (Space (m+3))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  σ : ℝ
  J : ℕ
  q : ℕ
  policy : ℕ → ℝ
  masks : PlanarFalconer.PolicyDescriptor → Finset (Sphere (m+3))
  Z : ℝ
public def PolicyJetData.context {m : ℕ} (P : PolicyJetData m) : PolicyContext m :=
  ⟨P.Q,P.ρ,P.profile,P.N,P.s,P.lam,P.σ,P.J,P.q,P.policy,P.masks,P.Z⟩
public inductive PolicyEnergy {m : ℕ} (K L : ℕ) (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3)) :
    PolicyContext m → PlanarFalconer.BranchState → ℝ → Prop
  | positive (P : PolicyJetData m) (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t)
      (lower : 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖)
      (upper : ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side) :
      PolicyEnergy K L Ψ w₀ P.context P.positiveBranchState (P.positiveCount w₀)
  | angular (P : PolicyJetData m) :
      PolicyEnergy K L Ψ w₀ P.context P.branchState (P.envelope K L Ψ)
namespace PolicyJetData
variable {m : ℕ}
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (policyDepth)
public def PolicyPositiveBound (m K L J : ℕ) (lam σ ε T Z : ℝ) (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ P : PolicyJetData m, P.σ = σ → P.lam = lam → P.J = J → P.Z = Z → N₀ ≤ P.N →
      P.i+1 ≤ P.J → P.a₀ = P.a → P.t₀ = P.t → P.a+100*P.q < P.t →
      P.σ*(P.N:ℝ) ≤ P.q →
      2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*lam+ε) ≤ M →
      (∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        ((2:ℝ)^P.N)^ε*(positiveCollisionCount w₀ P.Q P.ρ
          (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ M) →
      (∀ v, ∀ hv : v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        ∀ p, p = policyDepth P.policy P.N P.q P.a P.t → ∀ hap : P.a ≤ p,
        ∀ row, ∀ hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a),
        P.directWeight p lam σ ε *
          ((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child p hap row hrow).envelope K L Ψ ≤ M) →
      P.positiveCount w₀ ≤ 3*M+((2:ℝ)^P.N)^(-T)
public def PolicyFarBound (m K L : ℕ) (lam σ ε T : ℝ) (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ (P : PolicyJetData m), P.lam = lam → P.σ = σ →
      N₀ ≤ P.N → ∀ hsplit : P.a < P.splitDepth, 1 ≤ P.Z →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (P.splitDepth-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (P.splitDepth-P.a),
        P.farWeight P.splitDepth lam σ ε *
          (P.child P.splitDepth hsplit.le row hrow).envelope K L Ψ ≤ M) →
      (∀ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
        ENNReal.ofReal (P.farWeight b lam σ ε)*
          farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
            P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) ≤ ENNReal.ofReal M) →
      P.envelope K L Ψ ≤ 2*M+((2:ℝ)^P.N)^(-T)
public def PolicySuffixBound (m J : ℕ) (lam σ ε : ℝ) (N₀ : ℕ) : Prop :=
  ∀ P : PolicyJetData m,
      P.lam = lam → P.σ = σ → P.J = J → N₀ ≤ P.N → P.i ≤ P.J →
      P.a+100*P.q < P.t → P.a+P.t < 2*policyDepth P.policy P.N P.q P.a P.t →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ∀ (w₀ : Sphere (m+3)),
      P.positiveCount w₀ ≤ P.suffixWeight (policyDepth P.policy P.N P.q P.a P.t) lam σ ε *
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a (policyDepth P.policy P.N P.q P.a P.t) P.X P.Y).toReal
public structure PolicyRecursionBounds (m K L J : ℕ) (lam σ ε T Z : ℝ)
    (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop where
  graph : PolicyGraphBound m K L J lam σ ε T Z N₀ Ψ
  positive : PolicyPositiveBound m K L J lam σ ε T Z N₀ Ψ
  far : PolicyFarBound m K L lam σ ε T N₀ Ψ
  suffix : PolicySuffixBound m J lam σ ε N₀
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent policyDepth)
namespace PolicyJetData
variable {m : ℕ}
public def ChildrenBound (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ)
    (w₀ : Sphere (m+3)) (s : BranchState) (ε M : ℝ) : Prop :=
  ∀ u l, BranchStep P.policy P.N P.q P.σ s l u →
    ∀ x, PolicyEnergy K L Ψ w₀ P.context u x →
      ((2:ℝ)^P.N)^(branchExponent P.policy
        (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε s l u)*x ≤ M
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open PlanarFalconer
public def DimensionalProfileLipschitz (d : ℕ) (A : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i ≤ N, ∀ j ≤ N, |A i-A j| ≤ (d:ℝ)*|(i:ℝ)-j|/(N:ℝ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def PolicyJetData.rootBound {m : ℕ} (P : PolicyJetData m) (σ κ η : ℝ) : ℝ :=
  4^(sourceSmoothingLevels σ κ+1)*
    (((2:ℝ)^P.N)^(2*P.policy P.a-
      PlanarFalconer.potential P.policy P.a P.t (10*sourcePolicyBlock P.N κ)+
      500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ+η)+
      ((2:ℝ)^P.N)^(-10:ℝ))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
namespace PolicyJetData
variable {m : ℕ}
public def withNormalization (P : PolicyJetData m) (Z : ℝ) (hZ : 0 < Z) : PolicyJetData m :=
  { P with Z := Z, Z_pos := hZ }
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m K L : ℕ}
public def diagonal (P : PolicyJetData m) (X : List (Fin (m+3) → Bool))
    (hX : X.length = P.a) : PolicyJetData m :=
  { P with X := X, Y := X, X_length := hX, Y_length := hX }
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def rootBoundAt (P : PolicyJetData m) (c : ℕ) (σ κ η : ℝ) : ℝ :=
  4^(sourceSmoothingLevels σ κ+1)*
    (((2:ℝ)^P.N)^(2*P.policy c-
      PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
      500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ+η)+
      ((2:ℝ)^P.N)^(-10:ℝ))
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def outerList (P : PolicyJetData m) (c : ℕ) : Finset PolicyDescriptor :=
  insert (.parallel 0 c) P.list
public noncomputable def outerLongest (P : PolicyJetData m) (c : ℕ) : ℕ :=
  (P.outerList c).sup descriptorLength
theorem outerList_card (P : PolicyJetData m) (c : ℕ) :
    (P.outerList c).card ≤ (P.N+1)^4 := by
  have hN := P.N_pos
  have hbase := P.list_card
  have hcard := Finset.card_insert_le (.parallel 0 c) P.list
  have hone : 1 ≤ (P.N+1)^3 := one_le_pow₀ (by omega)
  have hpow : (P.N+1)^3+1 ≤ (P.N+1)^4 := by
    calc
      _ ≤ (P.N+1)^3+(P.N+1)^3 := by omega
      _ ≤ (P.N+1)^3*(P.N+1) := by nlinarith
      _ = _ := by ring
  exact hcard.trans ((Nat.add_le_add_right hbase 1).trans hpow)
theorem outerLongest_half (P : PolicyJetData m) {c : ℕ} (hc : 2*c ≤ P.N) :
    2*P.outerLongest c ≤ P.N := by
  have hlength (b) (hb : b ∈ P.outerList c) : descriptorLength b ≤ P.N/2 := by
    obtain rfl | hb := Finset.mem_insert.mp hb
    · simp only [descriptorLength,Nat.sub_zero]
      omega
    · have hp := PlanarFalconer.policyDescriptor_twice_length P.policy P.q_pos
        (Finset.mem_filter.mp hb).1
      have hN := P.base_N
      omega
  have hsup : P.outerLongest c ≤ P.N/2 := Finset.sup_le hlength
  omega
theorem outer_geometry (P : PolicyJetData m) {c : ℕ} (ha : P.a = 0) (ht : P.t = P.N)
    (hc : 4*c ≤ P.N) (hσ : 0 ≤ P.σ) (hσsmall : P.σ ≤ 1/100) :
    (c:ℝ)-P.a ≤ (P.t:ℝ)-c+2*P.σ*P.N ∧
    (P.outerLongest c:ℝ) ≤ (P.t:ℝ)-c+2*P.σ*P.N ∧
    10*P.σ*P.N ≤ (P.t:ℝ)-c := by
  have hcr : 4*(c:ℝ) ≤ P.N := by exact_mod_cast hc
  have hlong : 2*(P.outerLongest c:ℝ) ≤ P.N := by
    exact_mod_cast P.outerLongest_half (by omega : 2*c ≤ P.N)
  have hσN := mul_nonneg hσ (Nat.cast_nonneg P.N)
  have hsmall := mul_le_mul_of_nonneg_right hσsmall (Nat.cast_nonneg P.N : (0:ℝ) ≤ P.N)
  rw [ha,ht]
  push_cast
  constructor
  · nlinarith
  constructor <;> nlinarith
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def outerGraphData (P : PolicyJetData m) (σ : ℝ) (hσeq : P.σ = σ)
    (k : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hσ : 0 < P.σ) (hJ : 0 < P.J) (hi : P.i+1 ≤ P.J)
    (hNlist : Classical.choose (eventual_descriptor_list_scale 4 hB hσ) ≤ P.N)
    (hNwidth : Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ) ≤ P.N)
    (c : ℕ) (ha : P.a = 0) (ht : P.t = P.N) (hc : 4*c ≤ P.N)
    (hσsmall : P.σ ≤ 1/100)
    (hsep : ∀ b ∈ (P.outerList c), ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
      descriptorMaskRadius P.N P.σ b/2 ≤ dist w z)
    (c₀ C H : ℝ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt (m+3:ℕ) ≤ C) (hH : 0 ≤ H)
    (hlarge : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (hlargeπ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (S : Finset (Sphere (m+3))) (η : Sphere (m+3) → Sphere (m+3) → ℝ)
    (hcontrol : ∀ w ∈ S, ChartCapControl k (η w) (w : Space (m+3))
      (policyGraphRadius P.N P.a c P.σ c₀) H)
    (hnonneg : ∀ w ∈ S, ∀ z, 0 ≤ η w z) (hone : ∀ z, ∑ w ∈ S, η w z = 1) :
    JetStateGraphData (m+1) k (20*σ) B := by
  let p := c
  let g : ℕ := 0
  let δ := policyGraphRadius P.N P.a p P.σ c₀
  let τ := policyGraphWidth P.N p P.σ
  let E := descriptorListScale B P.N P.σ (P.outerLongest c) (P.outerList c)
  let Dsymbol := max 1 E
  let Dgraph := policyGraphScale P.N P.a p (P.outerLongest c) P.σ c₀ C
  have hap : P.a ≤ p := by dsimp [p]; omega
  have hpN : p ≤ P.N := by dsimp [p]; omega
  have hag : P.a ≤ g := by simp only [ha,g,Nat.le_refl]
  have hgp : g ≤ p := Nat.zero_le _
  have hgeometry := P.outer_geometry ha ht hc hσ.le hσsmall
  have hdepth : (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N := hgeometry.1
  have hlength : ((P.outerLongest c):ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N := hgeometry.2.1
  have hscale :=
    policy_graph_scale_data (m+3) P.N_pos hσ hc₀ hcsmall hC hCdim
      hdepth hlength hgeometry.2.2 hlarge hlargeπ
  have hδ := hscale.1
  have hδsmall := hscale.2.1
  have hτ := hscale.2.2.1
  have hDgraph := hscale.2.2.2.1
  have hcap := hscale.2.2.2.2.1
  have hendpoint := hscale.2.2.2.2.2.1
  have hphase := hscale.2.2.2.2.2.2.1
  have hfreq := hscale.2.2.2.2.2.2.2.1
  have hlist := (Classical.choose_spec (eventual_descriptor_list_scale 4 hB hσ))
    P.N hNlist (P.outerLongest c) (P.outerList c) (P.outerList_card c)
  have hE : E ≤ descriptorDerivativeScale P.N P.σ (P.outerLongest c) := by
    have hh := hlist.2
    have he : 0 ≤ E := by dsimp [E,descriptorListScale]; positivity
    linarith
  have hsymbol : Dsymbol ≤ descriptorDerivativeScale P.N P.σ (P.outerLongest c) :=
    max_le (by linarith [hlist.1]) hE
  have hsymbolGraph : 1+Dsymbol ≤ Dgraph := policy_graph_symbol_scale hC hc₀ hsymbol
  have hside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side = (2:ℝ)^(-(P.a:ℝ)) := by
    rw [P.Q.descendant_side,P.unit,hZ,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div]
  have hsmallside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side/(2:ℝ)^(g-P.a) = 1/(2:ℝ)^g := by
    rw [descendant_common_band_scale P.Q P.unit Z hZ hag,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  have hwidth : 2*τ+2*δ*(Real.sqrt (m+3:ℕ)*(1/(2:ℝ)^g)) ≤
      angularTestWidth P.N P.σ P.J (P.i+1) p := by
    have hh := (Classical.choose_spec (uniform_graph_parallel_width (m+3) hσ hJ))
      P.N hNwidth P.a g p (P.i+1) hag hi δ hδ.le
      (policyGraphRadius_le P.N P.a p P.σ c₀)
    simpa only [τ,policyGraphWidth_eq] using hh
  refine {
    Q := P.Q, unit := P.unit, ρ := P.ρ, profile := P.profile, N := P.N,
    s := P.s, lam := P.lam, regular := P.regular, N_pos := P.N_pos,
    a := P.a, p := p, g := g, ap := hap, pN := hpN, ag := hag, gp := hgp,
    σ := P.σ, σ_nonneg := hσ.le, gap := ?_, X := P.X, Y := P.Y,
    X_length := P.X_length, Y_length := P.Y_length, v := P.t,
    τ := τ, δ := δ, capBound := H, Dq := 1,
    Dmask := 8*max 1 ((2:ℝ)^(P.outerLongest c)*((2:ℝ)^P.N)^(-50*P.σ)),
    Dsymbol := Dsymbol, Dgraph := Dgraph,
    τ_pos := hτ, δ_pos := hδ, δ_small := hδsmall, capBound_nonneg := hH,
    Dq_nonneg := by norm_num, Dmask_one := ?_, Dsymbol_one := le_max_left _ _,
    Dgraph_one := hDgraph, symbol_scale := hsymbolGraph, cap_scale := hcap,
    endpoint_scale := ?_, phase_error := ?_,
    frequency := by simpa only [τ,Real.rpow_natCast,hσeq] using hfreq, test_scale := ?_,
    F := (P.outerList c), masks := P.masks, J := P.J, i := P.i, separated := hsep,
    mask_scale := ?_, list_scale := le_max_right _ _, parallel := Finset.mem_insert_self _ _,
    left_width := ?_, right_width := ?_, caps := S, partition := η,
    cap_control := hcontrol, cap_nonneg := hnonneg, partition_one := hone }
  · dsimp only [g]
    rw [ha,Nat.cast_zero,sub_self]
    positivity
  · have hh : 1 ≤ max 1 ((2:ℝ)^(P.outerLongest c)*((2:ℝ)^P.N)^(-50*P.σ)) := le_max_left _ _
    linarith
  · simpa only [hside P.X P.X_length] using hendpoint
  · rw [descendant_common_band_scale P.Q P.unit P.X P.X_length hap,
      hside P.X P.X_length]
    simpa only [δ,τ] using hphase
  · have htau : 4*τ*((2:ℝ)^(p-P.a)/(P.Q.descendant P.X).side) =
        4*((2:ℝ)^P.N)^(30*P.σ) := by
      dsimp only [τ]
      rw [P.Q.descendant_side,P.unit,P.X_length,policyGraphWidth_eq]
      have hp : (2:ℝ)^P.a*(2:ℝ)^(p-P.a) = (2:ℝ)^p := by
        rw [← pow_add,Nat.add_sub_of_le hap]
      rw [← hp]
      field_simp
    rw [htau]
    exact Nat.le_ceil _
  · intro b hb
    exact descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)
  · simpa only [hsmallside P.X P.X_length] using hwidth
  · simpa only [hsmallside P.Y P.Y_length] using hwidth
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public noncomputable def selfChildMaximum (G : JetStateGraphData n k α B)
    (K : ℕ) (A : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  childJetStateMaximum n K k G.Dq (G.F.filter (fun b => G.p < PlanarFalconer.descriptorAnchor b))
    G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
    G.X G.X (G.p-G.a) (profileModelMass G.profile G.N G.p) G.p G.v Ψ
public noncomputable def childTransform (G : JetStateGraphData n k α B) {K : ℕ}
    (A : ℝ) (f : DescriptorJetSymbol n K k G.F G.Dq)
    (X : List (Fin (n+2) → Bool)) (z : ℝ × Sphere (n+2)) : ℂ :=
  endpointTransform (G.ρ.restrict ((G.Q.descendant G.X).descendant X).carrier)
    (profileModelMass G.profile G.N G.p) (G.symbol f A) z.1 z.2
end JetStateGraphData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
public structure JetGraphAlignment {n k : ℕ} {α B : ℝ}
    (G H : JetStateGraphData n k α B) : Prop where
  N : H.N = G.N
  a : H.a = G.a
  p : H.p = G.p
  lam : H.lam = G.lam
  σ : H.σ = G.σ
  v : H.v = G.v
  τ : H.τ = G.τ
  δ : H.δ = G.δ
  Dgraph : H.Dgraph = G.Dgraph
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public noncomputable def twoProfileCoefficient (G H : JetStateGraphData n k α B) : ℝ :=
  2*11^(n+2)*((2:ℝ)^G.N)^(
    -(profileExcess (d := n+2) G.profile G.N G.p-profileExcess (d := n+2) G.profile G.N G.a)-
    (profileExcess (d := n+2) H.profile H.N H.p-profileExcess (d := n+2) H.profile H.N H.a)+
    min (PlanarFalconer.height (profileExcess (d := n+2) G.profile G.N) G.a G.p)
      (PlanarFalconer.height (profileExcess (d := n+2) H.profile H.N) H.a H.p)+
    (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*G.σ+4*(((n+2:ℕ):ℝ)+1)*G.lam)
public noncomputable def twoProfileError (G H : JetStateGraphData n k α B) (A C W T : ℝ) : ℝ :=
  (2:ℝ)^(((n+2:ℕ):ℝ)*(G.v-G.a))*
    ((profileModelMass G.profile G.N G.p/profileModelMass G.profile G.N G.a)*
      (profileModelMass H.profile H.N H.p/profileModelMass H.profile H.N H.a))^2*
    capGraphError (n+2) k A C W ((2:ℝ)^G.N) T
      (profileModelMass G.profile G.N G.p) (profileModelMass H.profile H.N H.p)
      G.capBound 1 G.Dgraph G.v G.τ G.caps.card
      ((G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
        (H.Q.descendant H.X).occupiedPaths H.ρ (H.p-H.a)).card
end JetStateGraphData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public def withGraphScale (G : JetStateGraphData n k α B) (D : ℝ) (hD : G.Dgraph ≤ D) :
    JetStateGraphData n k α B :=
  { G with
    Dgraph := D
    Dgraph_one := G.Dgraph_one.trans hD
    symbol_scale := G.symbol_scale.trans hD
    cap_scale := G.cap_scale.trans hD
    endpoint_scale := G.endpoint_scale.trans
      (mul_le_mul_of_nonneg_left hD (div_nonneg G.τ_pos.le (by norm_num))) }
end JetStateGraphData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def outerCoefficient (P Q : PolicyJetData m) (c : ℕ) : ℝ :=
  2*11^(m+3)*((2:ℝ)^P.N)^(
    -(profileExcess (d := m+3) P.profile P.N c-profileExcess (d := m+3) P.profile P.N P.a)-
    (profileExcess (d := m+3) Q.profile Q.N c-profileExcess (d := m+3) Q.profile Q.N Q.a)+
    min (PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a c)
      (PlanarFalconer.height (profileExcess (d := m+3) Q.profile Q.N) Q.a c)+
    (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*P.σ+4*(((m+3:ℕ):ℝ)+1)*P.lam)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def PolicyJetData.rootExponentAt {m : ℕ} (P : PolicyJetData m)
    (c : ℕ) (σ κ η : ℝ) : ℝ :=
  2*P.policy c-PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
    500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ+η
public noncomputable def outerRootLoss (m : ℕ) (lam σ κ η : ℝ) : ℝ :=
  500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) lam σ+σ)/κ+η
public noncomputable def outerGraphLoss (m : ℕ) (lam σ : ℝ) : ℝ :=
  (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def outerEntryExponent {m : ℕ} (P Q : PolicyJetData m) (c : ℕ) (κ : ℝ) : ℝ :=
  min (PlanarFalconer.height P.policy 0 c) (PlanarFalconer.height Q.policy 0 c)-
    (PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
      PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ))/2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
public noncomputable def twoProfilePairIntegral (_T : DescriptorInverseSymbols f g j R A B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag s : ℝ) (μ ν : Measure (Space (m+3))) (M P r : ℝ) : ℂ :=
  (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
              g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w
        ∂sphereMeasure (m+3) ∂μ.prod ν
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
public noncomputable def twoProfileInverseNormalizedSum {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) (M P a v r : ℝ) : ℂ :=
  ∑ z : DescriptorInverseFamilyIndex f g k,
    ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
      (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
      ((T z.1).coefficient N σ Af Ag U U z.2 : ℂ)*
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW z.1.val)
          (spatialEndpointFamily μ M s (((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
          (spatialEndpointFamily ν P s
            (fun x w => star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w))) r
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def endpointDistanceWeight {d : ℕ} (s : ℝ)
    (B C : Space d → Space d → ℝ) (z : Space d × Space d) : ℝ :=
  (dist z.1 z.2/s)^(-(((d:ℝ)-1)/2)) *
    B z.1 (NormedSpace.normalize (z.1-z.2)) * C z.2 (NormedSpace.normalize (z.1-z.2))
public noncomputable def endpointWeightedDistance {d : ℕ} (μ ν : Measure (Space d))
    (M P s : ℝ) (B C : Space d → Space d → ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => ENNReal.ofReal
    ((M⁻¹*P⁻¹)*endpointDistanceWeight s B C z))).map (fun z => dist z.1 z.2)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def descriptorNets (d N : ℕ) (σ : ℝ) : PolicyDescriptor → Finset (Sphere d) :=
  fun b => Classical.choose (finite_separated_cap_net d (descriptorMaskRadius_pos N σ b))
 theorem descriptorNets_separated (d N : ℕ) (σ : ℝ) (b : PolicyDescriptor) :
    ∀ w ∈ descriptorNets d N σ b, ∀ z ∈ descriptorNets d N σ b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z :=
  fun w hw z hz hne =>
    ((Classical.choose_spec (finite_separated_cap_net d (descriptorMaskRadius_pos N σ b))).1 w hw z hz hne).le
public noncomputable def regularRoot {m N : ℕ} (Q : DyadicCube (m+3)) (hQ : Q.side = 1)
    (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ) {s lam σ κ Z : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam profile)
    (hN : 0 < N) (hκ : 0 < κ) (hZ : 0 < Z) : PolicyJetData m where
  Q := Q
  unit := hQ
  ρ := ρ
  profile := profile
  N := N
  s := s
  lam := lam
  regular := hreg
  N_pos := hN
  σ := σ
  J := sourceSmoothingLevels σ κ
  i := 0
  q := sourcePolicyBlock N κ
  q_pos := PlanarFalconer.sourcePolicyBlock_pos hN hκ
  policy := profileExcess (d := m+3) profile N
  a₀ := 0
  t₀ := N
  a := 0
  t := N
  base_left := le_rfl
  base_right := le_rfl
  base_N := le_rfl
  X := []
  Y := []
  X_length := rfl
  Y_length := rfl
  masks := descriptorNets (m+3) N σ
  separated := fun b _ => descriptorNets_separated (m+3) N σ b
  Z := Z
  Z_pos := hZ
public noncomputable def regularOuterList {d : ℕ} (profile : ℝ → ℝ) (N : ℕ) (κ : ℝ) (c : ℕ) :
    Finset PolicyDescriptor :=
  insert (.parallel 0 c) (PlanarFalconer.remainingPolicyDescriptors
    (profileExcess (d := d) profile N) N (sourcePolicyBlock N κ) 0 N 0)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def regularOuterMask (Q : DyadicCube d) (ρ : Measure (Space d))
    (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ) : Space d → Space d → ℝ :=
  descriptorAmbientProduct Q ρ (fun u => profile (u/N)) N σ
    (PlanarFalconer.sourceSmoothingLevels σ κ) 0
    (regularOuterList (d := d) profile N κ c) (descriptorNets d N σ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {X ι : Type*} [MeasurableSpace X]
public noncomputable def finitePartitionMask (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ) : X → ℝ :=
  fun x => ∑ i ∈ F, (C i).indicator (w i) x
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def filteredEndpointDistance (μ ν : Measure (Space d))
    (Γ : Set (Space d × Space d)) (B C : Space d → Space d → ℝ) : Measure ℝ :=
  (((μ.prod ν).restrict Γ).withDensity (fun z => ENNReal.ofReal (endpointDistanceWeight 1 B C z))).map
    (fun z => dist z.1 z.2)
end Falconer
end OAI
end

open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators ContDiff FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate
open OAI.Falconer OAI.PlanarFalconer OAI.Falconer.Regularization
public class FalcCut5 : Prop where
  t0 : ∀ (d N : ℕ) (σ : ℝ) (b : OAI.PlanarFalconer.PolicyDescriptor) (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ OAI.Falconer.descriptorNets d N σ b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)
  t1 : ∀ {d : ℕ}, (1 : ℕ) ≤ d → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {M P s δ : ℝ}, (0 : ℝ) < M → (0 : ℝ) < P → (0 : ℝ) < δ → ∀ (B C : OAI.Falconer.Space d → OAI.Falconer.Space d → ℝ), (∀ (x w : OAI.Falconer.Space d), B x w ∈ Set.Icc (0 : ℝ) (1 : ℝ)) → (∀ (x w : OAI.Falconer.Space d), C x w ∈ Set.Icc (0 : ℝ) (1 : ℝ)) → (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂μ.prod ν, δ ≤ Dist.dist z.1 z.2 / s) → MeasureTheory.IsFiniteMeasure (OAI.Falconer.endpointWeightedDistance μ ν M P s B C)
  t2 : ∀ {d : ℕ} {σ δ : ℝ}, (0 : ℝ) < σ → σ ≤ (1 : ℝ) → (0 : ℝ) < δ → ∀ (Ψ : ℝ → ℝ), Measurable Ψ → (∀ (r : ℝ), Ψ r ≠ (0 : ℝ) → r ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (L : ℕ) (a v : ℝ), L ≤ N → (20 : ℝ) * σ * (↑N : ℝ) ≤ v - a → (↑L : ℝ) ≤ (v - a) / (2 : ℝ) + σ * (↑N : ℝ) → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)), (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂μ.prod ν, δ ≤ Dist.dist z.1 z.2 / (2 : ℝ) ^ (-a)) → ∀ᵐ (r : ℝ) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ, (1 : ℝ) ≤ OAI.Falconer.descriptorDerivativeScale N σ L ∧ OAI.Falconer.descriptorDerivativeScale N σ L ≤ ((2 : ℝ) ^ N) ^ (2 : ℕ) ∧ ((0 : ℝ) < r * (2 : ℝ) ^ (-a) ∧ OAI.Falconer.descriptorDerivativeScale N σ L ^ (2 : ℕ) ≤ r * (2 : ℝ) ^ (-a) ∧ r * (2 : ℝ) ^ (-a) ≤ (4 : ℝ) * (2 : ℝ) ^ (v - a)) ∧ ∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂μ.prod ν, (1 : ℝ) ≤ r * Dist.dist z.1 z.2 ∧ OAI.Falconer.descriptorDerivativeScale N σ L ^ (2 : ℕ) / (r * Dist.dist z.1 z.2) ≤ ((2 : ℝ) ^ N) ^ ((-16 : ℝ) * σ)
  t3 : ∀ (T : ℝ) {C W : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ W → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (q ε : ℝ), q ≤ (↑N : ℝ) → (0 : ℝ) ≤ ε → ε ≤ C * ((2 : ℝ) ^ N) ^ (-((T + (2 : ℝ)) / (2 : ℝ))) → (2 : ℝ) * (2 : ℝ) ^ q * ε ^ (2 : ℕ) * W ≤ ((2 : ℝ) ^ N) ^ (-T)
  t4 : ∀ (m k : ℕ) (A B : Fin (k + (1 : ℕ)) → ℝ) (U δ W : ℝ) (hδ : (0 : ℝ) < δ) (hW : (0 : ℝ) < W) {ε : ℝ}, (0 : ℝ) < ε → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (F G : Finset OAI.PlanarFalconer.PolicyDescriptor) (L : ℕ), F.card ≤ (N + (1 : ℕ)) ^ (4 : ℕ) → G.card ≤ (N + (1 : ℕ)) ^ (4 : ℕ) → OAI.Falconer.descriptorInverseShellCost (OAI.Falconer.descriptorRootSymbol (m + (1 : ℕ)) F L) (OAI.Falconer.descriptorRootSymbol (m + (1 : ℕ)) G L) k A B (1 : ℝ) (1 : ℝ) U δ W hδ hW ≤ ((2 : ℝ) ^ N) ^ ε
  t5 : ∀ {n h : ℕ}, h ≤ n → ∀ {w : OAI.Falconer.Space (n + (1 : ℕ))}, ‖w‖ = (1 : ℝ) → ∃ (e : OAI.Falconer.Space h →ₗᵢ[ℝ] OAI.Falconer.Space (n + (1 : ℕ))), ∀ (i : Fin h), Inner.inner ℝ w ((e : OAI.Falconer.Space h → OAI.Falconer.Space (n + (1 : ℕ))) ((EuclideanSpace.basisFun (Fin h) ℝ : Fin h → EuclideanSpace ℝ (Fin h)) i)) = (0 : ℝ)
  t6 : ∀ (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (n : ℕ) {κ T : ℝ} (hκ : 0 < κ),
    ∃ k : ℕ, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ L : ℕ,
      ∃ A B : Fin (k+1) → ℝ, (∀ j, 1 ≤ A j) ∧ (∀ j, 1 ≤ B j) ∧
      ∀ R E δ W C₀ : ℝ, 1 ≤ R → 1 ≤ E → E ≤ R^2 → ∀ (hδ : 0 < δ) (hW : 0 < W), 1 ≤ C₀ →
      ∀ (Q₁ Q₂ : DyadicCube (n+3)) (ρ₁ ρ₂ : Measure (Space (n+3)))
        (profile₁ profile₂ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
        (F G : Finset PolicyDescriptor) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (n+3))),
      (∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      (∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      ∀ (μ ν : Measure (Space (n+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (M P s : ℝ), 0 < M → 0 < P → 0 < s →
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W) →
      (∀ᵐ z : Space (n+3) × Space (n+3) ∂μ.prod ν,
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (n+2)) : Space (n+3))‖ ≤ 1/8) →
      (∀ x y l, l ≤ 2*(k+1)+(n+2)+1 → ∀ w : Sphere (n+3),
        ‖iteratedFDeriv ℝ l (fun t =>
          (descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁ x t : ℂ)*
          (descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂ y t : ℂ)) w‖ ≤ C₀*E^l) →
      ∀ U : ℝ, 0 < U → ∀ (a v : ℝ) (Ψ : ℝ → ℝ),
      Measurable Ψ → (∀ x, 0 ≤ Ψ x) → (∀ x ≤ 0, Ψ x = 0) →
      (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
      ∀ [IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      (∀ᵐ r ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ,
        0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) →
      (∀ᵐ r ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ,
        ∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧ E^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ energy : ℝ,
      (∀ (u : DescriptorJetSymbol (n+1) (2*k) L F 1)
        (w : DescriptorJetSymbol (n+1) (2*k) L G 1),
        independentAngularEnergy a v Ψ
          (fun z => endpointTransform μ M (u.value Q₁ ρ₁ profile₁ N σ J i S₁ U) z.1 z.2)
          (fun z => endpointTransform ν P (w.value Q₂ ρ₂ profile₂ N σ J i S₂ U) z.1 z.2) ≤ energy) →
      let f := descriptorRootSymbol (n+1) F (L+2*k)
      let g := descriptorRootSymbol (n+1) G (L+2*k)
      let left := descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁
      let right := descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂
      (2:ℝ)^(-a) * (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)),
        ‖charFun (endpointWeightedDistance μ ν M P s left right) r‖^2) ≤
        2*(descriptorInverseShellCost f g k A B 1 1 U δ W hδ hW*energy)+
        2*(2:ℝ)^(v-a)*
          (|M⁻¹*P⁻¹| *((δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C₀*R^(-T))*(μ.prod ν).real univ))^2*
          (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ
  t7 : ∀ (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    {χ β : ℝ} (hχ : 0 < χ) (hβ : 0 < β)
    (hκsmall : κ ≤ 1/1000) (hTβ : β/2 ≤ T)
    (hentrySmall : β+((m+3:ℕ)+4)*lam < χ/4)
    (hdecay : ((m+3:ℕ)+4)*lam+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ ≤ β/8)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ),
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = lam → Q.lam = lam →
      P.s = (m+3:ℕ)/2+χ → Q.s = (m+3:ℕ)/2+χ →
      P.σ = σ → Q.σ = σ → P.J = sourceSmoothingLevels σ κ → Q.J = sourceSmoothingLevels σ κ →
      P.q = sourcePolicyBlock P.N κ → Q.q = sourcePolicyBlock Q.N κ →
      P.Z = Z → Q.Z = Z → P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i = 0 → Q.i = 0 →
      P.policy = profileExcess (d := m+3) P.profile P.N →
      Q.policy = profileExcess (d := m+3) Q.profile Q.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Q.masks b,
        dist w c ≤ descriptorMaskRadius Q.N Q.σ b/2) →
      (∀ b, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      ∃ c : ℕ, 4*c ≤ P.N ∧ c+100*P.q < P.N ∧
        β*P.N/(2*(m+3:ℕ)) ≤ (c:ℝ) ∧
      ∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
      independentAngularEnergy P.a P.t Ψ
        (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
          (profileModelMass P.profile P.N P.a)
          (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
        (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
          (profileModelMass Q.profile Q.N Q.a)
          (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤
      ((2:ℝ)^P.N)^(-β/4)
  t8 : ∀ {m : ℕ} (hm : (0 : ℕ) < m) {v : OAI.Falconer.Space m}, ‖v‖ = (1 : ℝ) → ∃ (R : OAI.Falconer.Space m ≃ₗᵢ[ℝ] OAI.Falconer.Space m), (R : OAI.Falconer.Space m → OAI.Falconer.Space m) v = (EuclideanSpace.basisFun (Fin m) ℝ : Fin m → EuclideanSpace ℝ (Fin m)) ⟨(0 : ℕ), hm⟩
  t9 : ∀ {d : ℕ} {ι : Type 0} [inst : Fintype ι] (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (A D : ι → Set (OAI.Falconer.Space d)), (∀ (i : ι), MeasurableSet (A i) ∧ MeasurableSet (D i)) → (Pairwise fun (i j : ι) => Disjoint (A i ×ˢ D i) (A j ×ˢ D j)) → ∀ (B C : OAI.Falconer.Space d → OAI.Falconer.Space d → ℝ), OAI.Falconer.filteredEndpointDistance μ ν (⋃ (i : ι), A i ×ˢ D i) B C = ∑ i : ι, OAI.Falconer.endpointWeightedDistance (μ.restrict (A i)) (ν.restrict (D i)) (1 : ℝ) (1 : ℝ) (1 : ℝ) B C
  t10 : ∀ {X : Type 0} {ι : Type 0} (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ), (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (C i) (C j)) → (∀ i ∈ F, ∀ (x : X), w i x ∈ Set.Icc (0 : ℝ) (1 : ℝ)) → ∀ (x : X), OAI.Falconer.finitePartitionMask F C w x ∈ Set.Icc (0 : ℝ) (1 : ℝ)
  t11 : ∀ {X : Type 0} {ι : Type 0} [inst : MeasurableSpace X] (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ), (∀ i ∈ F, MeasurableSet (C i)) → (∀ i ∈ F, Measurable (w i)) → Measurable (OAI.Falconer.finitePartitionMask F C w)
  t12 : ∀ {X : Type 0} {ι : Type 0} (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ), (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (C i) (C j)) → ∀ {i : ι}, i ∈ F → ∀ {x : X}, x ∈ C i → OAI.Falconer.finitePartitionMask F C w x = w i x
  t13 : ∀ {X : Type 0} {ι : Type 0} [inst : MeasurableSpace X] (π_ : MeasureTheory.Measure X) (F : Finset ι) (C : ι → Set X) (w : X → ℝ) (v : ι → X → ℝ) (f : X → ℝ), (∀ i ∈ F, MeasurableSet (C i)) → Measurable w → (∀ i ∈ F, Measurable (v i)) → Measurable f → (∀ (x : X), (0 : ℝ) ≤ w x) → (∀ i ∈ F, ∀ (x : X), (0 : ℝ) ≤ v i x) → MeasureTheory.Measure.map f (π_.withDensity fun (x : X) => ENNReal.ofReal (w x * OAI.Falconer.finitePartitionMask F C v x)) = ∑ i ∈ F, MeasureTheory.Measure.map f ((π_.restrict (C i)).withDensity fun (x : X) => ENNReal.ofReal (w x * v i x))
  t14 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (x c z y : E) {r D W : ℝ}, (0 : ℝ) < r → r ≤ ‖c - x‖ → z ≠ x → ‖z - c‖ ≤ D → ‖y - c‖ ≤ D → ‖OAI.Falconer.perpendicularPart (NormedSpace.normalize (z - x)) (y - x)‖ ≤ W → ‖OAI.Falconer.perpendicularPart (NormedSpace.normalize (c - x)) (y - z)‖ ≤ W + (8 : ℝ) * D ^ (2 : ℕ) / r
  t15 : ∀ {n : ℕ} {ρ : ℝ}, (0 : ℝ) < ρ → (0 : ℝ) < OAI.Falconer.gaussianLocalBandConstant n ρ
  t16 : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] (A : Fin h → OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) < r → ∫⁻ (z : OAI.Falconer.Space h), OAI.Falconer.gaussianPointMass μ r (A, z) = ENNReal.ofReal ((2 : ℝ) ^ h) * (μ : Set (OAI.Falconer.Space d) → ENNReal) Set.univ
  t17 : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] (r : ℝ), Measurable (@OAI.Falconer.gaussianPointMass d h μ r)
  t18 : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] (A : Fin h → OAI.Falconer.Space d) (z : OAI.Falconer.Space h) (r : ℝ), MeasureTheory.IsFiniteMeasure (OAI.Falconer.gaussianPointSliceMeasure μ A z r)
  t19 : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (A : Fin h → OAI.Falconer.Space d) (z : OAI.Falconer.Space h) (r : ℝ), (OAI.Falconer.gaussianPointSliceMeasure μ A z r : Set (OAI.Falconer.Space d) → ENNReal) Set.univ = OAI.Falconer.gaussianPointMass μ r (A, z)
  t20 : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] (p : (Fin h → OAI.Falconer.Space d) × OAI.Falconer.Space h) (r ρ : ℝ), ((OAI.Falconer.gaussianPointSliceMeasure μ p.1 p.2 r).prod (OAI.Falconer.gaussianPointSliceMeasure μ p.1 p.2 r) : Set (OAI.Falconer.Space d × OAI.Falconer.Space d) → ENNReal) {z : OAI.Falconer.Space d × OAI.Falconer.Space d | Dist.dist z.1 z.2 < ρ} = ENNReal.ofReal (r ^ (-(↑h : ℝ))) ^ (2 : ℕ) * OAI.Falconer.gaussianPointCloseMass μ p r ρ
  t21 : ∀ {n h : ℕ} (B : Fin h → OAI.Falconer.Space (n + (1 : ℕ))) (ε : ℝ), MeasurableSet (OAI.Falconer.gaussianRowNeighborhood B ε)
  t22 : ∀ {n h : ℕ} (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ),
    ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E ≤
      ∫⁻ A : Fin h → Space (n+1), (∫⁻ z : Space h,
        (gaussianPointSliceMeasure μ A z r).prod (gaussianDirectionSliceMeasure ν A r) E)
        ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)))
  t23 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) {K r : ℝ}, (0 : ℝ) ≤ K → (∀ (x : OAI.Falconer.Space d), ‖((↑(OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space d →ₗ[ℝ] OAI.Falconer.Space h).kerᗮ.starProjection : OAI.Falconer.Space d → OAI.Falconer.Space d) x‖ ≤ K * ‖(OAI.Falconer.gaussianRowMap A : OAI.Falconer.Space d → OAI.Falconer.Space h) x‖) → ∀ {w : (↑(OAI.Falconer.Sphere d) : Type)}, w ∈ OAI.Falconer.gaussianDirectionBand A r → ‖((↑(OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space d →ₗ[ℝ] OAI.Falconer.Space h).kerᗮ.starProjection : OAI.Falconer.Space d → OAI.Falconer.Space d) (↑w : OAI.Falconer.Space d)‖ ≤ K * ((↑h : ℝ) * r)
  t24 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (z : OAI.Falconer.Space h) {K r : ℝ}, (0 : ℝ) ≤ K → (∀ (x : OAI.Falconer.Space d), ‖((↑(OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space d →ₗ[ℝ] OAI.Falconer.Space h).kerᗮ.starProjection : OAI.Falconer.Space d → OAI.Falconer.Space d) x‖ ≤ K * ‖(OAI.Falconer.gaussianRowMap A : OAI.Falconer.Space d → OAI.Falconer.Space h) x‖) → ∀ {x y : OAI.Falconer.Space d}, x ∈ OAI.Falconer.gaussianPointBand A z r → y ∈ OAI.Falconer.gaussianPointBand A z r → ‖((↑(OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space d →ₗ[ℝ] OAI.Falconer.Space h).kerᗮ.starProjection : OAI.Falconer.Space d → OAI.Falconer.Space d) (x - y)‖ ≤ K * ((↑h : ℝ) * ((2 : ℝ) * r))
  t25 : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {r : ℝ}, (0 : ℝ) ≤ r → ∀ (ρ : ℝ), ∫⁻ (p : (Fin h → OAI.Falconer.Space d) × OAI.Falconer.Space h), OAI.Falconer.gaussianPointCloseMass μ p r ρ ∂(OAI.Falconer.gaussianRows d h).prod MeasureTheory.MeasureSpace.volume ≤ ∫⁻ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) in {z : OAI.Falconer.Space d × OAI.Falconer.Space d | Dist.dist z.1 z.2 < ρ}, ENNReal.ofReal (((2 : ℝ) * r) ^ h) * (OAI.Falconer.gaussianRows d h : Set (Fin h → OAI.Falconer.Space d) → ENNReal) {A : Fin h → OAI.Falconer.Space d | ∀ (i : Fin h), |Inner.inner ℝ (z.1 - z.2) (A i)| ≤ (2 : ℝ) * r} ∂μ.prod μ
  t26 : ∀ {d h : ℕ} (x y : OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) < r → ENNReal.ofReal (((2 : ℝ) * r) ^ h) * (OAI.Falconer.gaussianRows d h : Set (Fin h → OAI.Falconer.Space d) → ENNReal) {A : Fin h → OAI.Falconer.Space d | ∀ (i : Fin h), |Inner.inner ℝ (x - y) (A i)| ≤ (2 : ℝ) * r} ≤ ENNReal.ofReal (((4 : ℝ) * OAI.Falconer.gaussianVectorBandConstant * r ^ (2 : ℕ) / (Dist.dist x y + r)) ^ h)
  t27 : ∀ {d : ℕ} (e : OAI.Falconer.Space d ≃ₗᵢ[ℝ] OAI.Falconer.Space d) (x y : OAI.Falconer.Space d), NormedSpace.normalize ((e : OAI.Falconer.Space d → OAI.Falconer.Space d) x - (e : OAI.Falconer.Space d → OAI.Falconer.Space d) y) = (e : OAI.Falconer.Space d → OAI.Falconer.Space d) (NormedSpace.normalize (x - y))
  t28 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {x y : E}, (1 : ℝ) ≤ ‖x‖ → y ≠ (0 : E) → Dist.dist (NormedSpace.normalize x) (NormedSpace.normalize y) ≤ (2 : ℝ) * Dist.dist x y
  t29 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {u v : E} {r : ℝ}, r ≤ ‖u‖ → v ≠ (0 : E) → r * Dist.dist (NormedSpace.normalize u) (NormedSpace.normalize v) ≤ (2 : ℝ) * Dist.dist u v
  t30 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (v : E), OAI.Falconer.perpendicularPart (NormedSpace.normalize v) v = (0 : E)
  t31 : ∀ {w : OAI.Falconer.Space (2 : ℕ)}, Dist.dist w ((EuclideanSpace.basisFun (Fin (2 : ℕ)) ℝ : Fin (2 : ℕ) → EuclideanSpace ℝ (Fin (2 : ℕ))) (0 : Fin (2 : ℕ))) ≤ (1 / 4 : ℝ) → (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) < w.ofLp (0 : Fin (2 : ℕ)) ∧ |OAI.Falconer.planarSlope w| ≤ (1 / 2 : ℝ)
  t32 : ∀ {W : Type 0} (q : W → OAI.Falconer.Space (2 : ℕ)), (∀ (w : W), ‖q w‖ = (1 : ℝ)) → (∀ (w : W), (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) < (q w).ofLp (0 : Fin (2 : ℕ))) → ∀ (a r : ℝ), {w : W | |OAI.Falconer.planarSlope (q w) - a| ≤ r} ⊆ {w : W | Dist.dist (q w) (NormedSpace.normalize (OAI.Falconer.slopeVector a)) ≤ (2 : ℝ) * r}
  t33 : ∀ {w x a : OAI.Falconer.Space (2 : ℕ)} {ε : ℝ}, w.ofLp (0 : Fin (2 : ℕ)) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) → |OAI.Falconer.planarSlope w| ≤ (1 / 2 : ℝ) → ‖OAI.Falconer.perpendicularPart w (x - a)‖ ≤ ε → |x.ofLp (1 : Fin (2 : ℕ)) - OAI.Falconer.planarSlope w * x.ofLp (0 : Fin (2 : ℕ)) - OAI.Falconer.planarIntercept w a| ≤ (3 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * ε
  t34 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ) (x w : OAI.Falconer.Space d), OAI.Falconer.regularOuterMask Q ρ profile N σ κ c x w ∈ Set.Icc (0 : ℝ) (1 : ℝ)
  t35 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ), Measurable (Function.uncurry (OAI.Falconer.regularOuterMask Q ρ profile N σ κ c))
  t36 : ∀ {n : ℕ} (u : (↑(OAI.Falconer.Sphere (n + (1 : ℕ))) : Type)) (x y : OAI.Falconer.Space (n + (1 : ℕ))), ‖NormedSpace.normalize ((OAI.Falconer.reverseNorthRotation u : OAI.Falconer.Space (n + (1 : ℕ)) → OAI.Falconer.Space (n + (1 : ℕ))) x - (OAI.Falconer.reverseNorthRotation u : OAI.Falconer.Space (n + (1 : ℕ)) → OAI.Falconer.Space (n + (1 : ℕ))) y) - (↑(OAI.Falconer.gnomonicChart (0 : OAI.Falconer.Space n)) : OAI.Falconer.Space (n + (1 : ℕ)))‖ = ‖NormedSpace.normalize (y - x) - (↑u : OAI.Falconer.Space (n + (1 : ℕ)))‖
  t37 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (e : OAI.Falconer.Space h →ₗᵢ[ℝ] OAI.Falconer.Space d) {ε : ℝ}, (∀ (i : Fin h), ‖A i - (e : OAI.Falconer.Space h → OAI.Falconer.Space d) ((EuclideanSpace.basisFun (Fin h) ℝ : Fin h → EuclideanSpace ℝ (Fin h)) i)‖ ≤ ε) → (↑h : ℝ) * ε ≤ (1 / 2 : ℝ) → Module.finrank ℝ ↥(↑(OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space d →ₗ[ℝ] OAI.Falconer.Space h).ker = d - h
  t38 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (e : OAI.Falconer.Space h →ₗᵢ[ℝ] OAI.Falconer.Space d) {ε : ℝ}, (∀ (i : Fin h), ‖A i - (e : OAI.Falconer.Space h → OAI.Falconer.Space d) ((EuclideanSpace.basisFun (Fin h) ℝ : Fin h → EuclideanSpace ℝ (Fin h)) i)‖ ≤ ε) → (↑h : ℝ) * ε ≤ (1 / 2 : ℝ) → ∀ (x : OAI.Falconer.Space d), ‖((↑(OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space d →ₗ[ℝ] OAI.Falconer.Space h).kerᗮ.starProjection : OAI.Falconer.Space d → OAI.Falconer.Space d) x‖ ≤ (2 : ℝ) * ‖(OAI.Falconer.gaussianRowMap A : OAI.Falconer.Space d → OAI.Falconer.Space h) x‖
  t39 : ∀ {d m : ℕ} (V : Submodule ℝ (OAI.Falconer.Space d)) (hm : Module.finrank ℝ ↥V = m), Continuous (OAI.Falconer.slicePointCoordinates V hm)
  t40 : ∀ {n h : ℕ} (e : OAI.Falconer.Space h →ₗᵢ[ℝ] OAI.Falconer.Space (n + (1 : ℕ))) (w₀ : OAI.Falconer.Space (n + (1 : ℕ))), (∀ (i : Fin h), Inner.inner ℝ w₀ ((e : OAI.Falconer.Space h → OAI.Falconer.Space (n + (1 : ℕ))) ((EuclideanSpace.basisFun (Fin h) ℝ : Fin h → EuclideanSpace ℝ (Fin h)) i)) = (0 : ℝ)) → ∀ {w : OAI.Falconer.Space (n + (1 : ℕ))} {ρ : ℝ}, Dist.dist w w₀ ≤ ρ → ∀ (i : Fin h), |Inner.inner ℝ w ((e : OAI.Falconer.Space h → OAI.Falconer.Space (n + (1 : ℕ))) ((EuclideanSpace.basisFun (Fin h) ℝ : Fin h → EuclideanSpace ℝ (Fin h)) i))| ≤ ρ
  t41 : ∀ {d : ℕ} {σ κ : ℝ}, (0 : ℝ) < σ → (0 : ℝ) < κ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, (0 : ℕ) < N → ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (profile : ℝ → ℝ), ∀ c ≤ N, ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (x y : OAI.Falconer.Space d), x ∈ Q.carrier → x ≠ y → (x, y) ∈ G → (x, y) ∉ OAI.Falconer.allDescriptorTestBad w₀ Q ρ (fun (u : ℝ) => profile (u / (↑N : ℝ))) N σ (OAI.PlanarFalconer.sourceSmoothingLevels σ κ) G → OAI.Falconer.regularOuterMask Q ρ profile N σ κ c x (NormedSpace.normalize (x - y)) = (1 : ℝ) ∧ OAI.Falconer.regularOuterMask Q ρ profile N σ κ c x (NormedSpace.normalize (y - x)) = (1 : ℝ)
  t42 : ∀ (d K P : ℕ) {σ : ℝ}, (0 : ℝ) < σ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q₁ Q₂ : OAI.Falconer.DyadicCube d) (ρ₁ ρ₂ : MeasureTheory.Measure (OAI.Falconer.Space d)) (f₁ f₂ : ℝ → ℝ) (J i L : ℕ) (F G : Finset OAI.PlanarFalconer.PolicyDescriptor) (S₁ S₂ : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), F.card ≤ (N + (1 : ℕ)) ^ P → G.card ≤ (N + (1 : ℕ)) ^ P → (∀ b ∈ F, OAI.PlanarFalconer.descriptorLength b ≤ L) → (∀ b ∈ G, OAI.PlanarFalconer.descriptorLength b ≤ L) → (∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ (x y : OAI.Falconer.Space d), ∀ k ≤ K, ∀ (w : OAI.Falconer.Space d), ‖iteratedFDeriv ℝ k (fun (t : OAI.Falconer.Space d) => (↑(OAI.Falconer.descriptorAmbientProduct Q₁ ρ₁ f₁ N σ J i F S₁ x t) : ℂ) * (↑(OAI.Falconer.descriptorAmbientProduct Q₂ ρ₂ f₂ N σ J i G S₂ y t) : ℂ)) w‖ ≤ (2 : ℝ) ^ K * OAI.Falconer.descriptorDerivativeScale N σ L ^ k
end

section
namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2] [_c3 : FalcCut3] [_c4 : FalcCut4], FalcCut5
def H2 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2] [_c3 : FalcCut3] [_c4 : FalcCut4], FalcCut5 → ∀ d : ℕ, 2 ≤ d → ∀ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)), MeasureTheory.IsProbabilityMeasure μ → IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C → (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t → μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) → 0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}
theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 _c0 _c1 _c2 _c3 _c4 => @h2 _c0 _c1 _c2 _c3 _c4 (@h1 _c0 _c1 _c2 _c3 _c4)
end OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
