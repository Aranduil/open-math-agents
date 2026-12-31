import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∃ D : ℕ,
    ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ ω ∈ F,
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0) →
    ∃ (N m : ℕ) (x : Fin N → HSpace n) (v : Fin N → Fin k → ℂ)
      (y c : Fin N → Fin (n+1) → ℂ) (a : Fin (n+1) → Fin m → ℂ)
      (q : Fin m → Fin (D+1)) (p : Fin m → Fin k → ℕ),
      (∀ i, x i ∈ X) ∧ (∀ ω ∈ F, ∃ i, ω (x i) ≠ 0) ∧
      (∀ i j l, c i j * y i l = x i (l,j)) ∧
      (∀ r, (q r).val + ∑ t, p r t ≤ D+1) ∧
      ∀ i l, (y i l)^(D+1) =
        ∑ r, a l r * (∏ t, v i t ^ p r t) * y i l ^ (q r).val

def H2 : Prop :=
  ∀ n k D : ℕ, ∃ J : ℕ, 0 < J ∧
  ∀ (m : ℕ) (q : Fin m → Fin (D+1)) (p : Fin m → Fin k → ℕ)
    (b : Fin (n+1) → Fin m → ℂ),
    (∀ (l : Fin (n+1)) (g : Fin k → Fin 32) (z : ℂ),
      let c := fun r => b l r * ∏ t, ((g t).val:ℂ) ^ p r t
      z^(D+1) = ∑ r, c r * z ^ (q r).val →
      ((D:ℂ)+1)*z^D ≠ ∑ r, c r * (q r).val * z ^ ((q r).val-1)) →
    ∃ (U : ℝ) (r : ℕ), 1 ≤ U ∧
    let V := Fin r → ℂ
    ∃ (d : Fin J → Fin (n+1) → ℂ)
      (L : Fin J → (Fin k → ℂ) →L[ℂ] V)
      (B : Fin J → V →L[ℂ] V →L[ℂ] V) (h : Fin (n+1) → Fin r),
      (∀ j, ‖d j‖ ≤ U ∧ ‖L j‖ ≤ U ∧ ‖B j‖ ≤ U) ∧
      ∀ (w : Fin k → ℂ) (z : Fin (n+1) → ℂ),
        (∀ l, z l^(D+1) =
          ∑ i, b l i * (∏ t, w t ^ p i t) * z l ^ (q i).val) →
        ∀ g : Fin k → Fin 32,
          let t := fun a => w a - ((g a).val:ℂ)
          ‖t‖ ≤ U⁻¹ → ∃ (j : Fin J) (y : V),
            ‖y‖ ≤ U * ‖t‖ ∧ y = L j t + B j y y ∧
            ∀ l, z l = d j l + y (h l)

open Polynomial
open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1.GridLift

-- Grid separation and the product estimate use GridLift.grid_gap and GridLift.avoid
-- from the parent reduction.
lemma grid_unique {x y : Fin 32} {z : ℂ} (hx : ‖z - (x.val : ℂ)‖ ≤ 1/3)
    (hy : ‖z - (y.val : ℂ)‖ ≤ 1/3) : x = y := by
  by_contra h
  have gap := grid_gap h
  have a := dist_triangle (y.val:ℂ) z (x.val:ℂ)
  simp only [dist_eq_norm] at a
  rw [norm_sub_rev (y.val:ℂ) z] at a
  linarith

lemma conjugate_values (z : integralClosure ℤ ℂ) :
    (Set.range fun σ : integralClosure ℤ ℂ →+* ℂ => σ z).Finite := by
  let O := ↥(integralClosure ℤ ℂ)
  let P := minpoly ℤ z
  have h : IsIntegral ℤ z := Algebra.IsIntegral.isIntegral z
  have mg : (P.map (algebraMap ℤ ℂ)).Monic := (minpoly.monic h).map _
  apply (Polynomial.finite_setOfPred_isRoot mg.ne_zero).subset
  rintro _ ⟨σ,rfl⟩
  change (P.map (algebraMap ℤ ℂ)).eval (σ z) = 0
  rw [← eval₂_eq_eval_map, ← aeval_def]
  have hm := congrArg (σ.toIntAlgHom) (minpoly.aeval ℤ z)
  rw [← aeval_algHom_apply,map_zero] at hm
  exact hm

lemma scalar_lift {m D : ℕ} (q : Fin m → Fin (D+1))
    (c : Fin m → integralClosure ℤ ℂ) {v : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (small : ‖v^(D+1) - ∑ r, (c r : ℂ) * v ^ (q r).val‖ < δ ^ (D+1)) :
    ∃ z : integralClosure ℤ ℂ, ‖(z:ℂ)-v‖ < δ ∧
      z^(D+1) = ∑ r, c r * z ^ (q r).val := by
  let O := ↥(integralClosure ℤ ℂ)
  let t : O[X] := ∑ r, C (c r) * X ^ (q r).val
  have ht : t.natDegree ≤ D := natDegree_sum_le_of_forall_le _ _
    (fun r _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (q r).isLt))
  let f : O[X] := X^(D+1) - t
  have hd : t.natDegree < (X^(D+1):O[X]).natDegree := by rw [natDegree_X_pow]; omega
  have mf : f.Monic := (monic_X_pow _).sub_of_left (degree_lt_degree hd)
  let g : ℂ[X] := f.map (algebraMap O ℂ)
  have mg : g.Monic := mf.map _
  have dg : g.natDegree = D+1 := (mf.natDegree_map _).trans
    ((natDegree_sub_eq_left_of_natDegree_lt hd).trans (natDegree_X_pow _))
  have ev (x : ℂ) : g.eval x = x^(D+1) - ∑ r, (c r : ℂ) * x ^ (q r).val := by
    dsimp [g,f,t]
    simp only [Polynomial.map_sub, Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
      Polynomial.map_mul,Polynomial.map_C,eval_sub,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C]
    rfl
  have ex : ∃ z ∈ g.roots, ‖v-z‖ < δ := by
    by_contra! no
    have a := avoid v δ hδ.le g.roots no
    rw [← (IsAlgClosed.splits g).natDegree_eq_card_roots,dg,
      ← (IsAlgClosed.splits g).eval_eq_prod_roots_of_monic mg v,ev] at a
    exact small.not_ge a
  obtain ⟨x,hx,dx⟩ := ex
  have hx0 : g.eval x = 0 := (mem_roots mg.ne_zero).mp hx
  have int : IsIntegral O x := by
    refine ⟨f,mf,?_⟩
    rw [eval₂_eq_eval_map]
    exact hx0
  let z : O := ⟨x,isIntegral_trans x int⟩
  refine ⟨z,by rw [norm_sub_rev];exact dx,?_⟩
  let φ : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  apply (show Function.Injective φ from fun _ _ e => Subtype.ext e)
  simp only [map_pow,map_sum,map_mul]
  rw [ev] at hx0
  exact sub_eq_zero.mp hx0

lemma power_budget {U X : ℝ} {D a b : ℕ} (hu : 1 ≤ U) (hx : U ≤ X) (hb : b ≤ D)
    (ha : a+b ≤ D+1) :
    U^a * X^b ≤ U * X^D := by
  have ux : 1 ≤ X := hu.trans hx
  have pu : 0 ≤ U := zero_le_one.trans hu
  have px : 0 ≤ X := zero_le_one.trans ux
  cases a with
  | zero =>
    rw [pow_zero]
    exact mul_le_mul hu (pow_le_pow_right₀ ux hb) (by positivity) pu
  | succ c =>
    rw [pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pu
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pu hx c) (pow_nonneg px b))
    rw [← pow_add]
    exact pow_le_pow_right₀ ux (by omega)

lemma growth {m k D : ℕ} {q : Fin m → Fin (D+1)} {p : Fin m → Fin k → ℕ}
    (deg : ∀ r, (q r).val + ∑ t, p r t ≤ D+1) (b : Fin m → ℂ) (w : Fin k → ℂ) (z : ℂ)
    (hz : z^(D+1) = ∑ r, b r * (∏ t, w t ^ p r t) * z ^ (q r).val) :
    ‖z‖ ≤ (1 + ∑ r, ‖b r‖) * (1+‖w‖) := by
  let U := 1+‖w‖
  have hu : 1 ≤ U := by dsimp [U]; simp
  have pu : 0 < U := lt_of_lt_of_le one_pos hu
  by_contra! hn
  have hc : 0 ≤ ∑ r, ‖b r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hx : U ≤ ‖z‖ := by
    change (1+∑ r, ‖b r‖)*U < ‖z‖ at hn
    linarith only [hn,mul_nonneg hc pu.le]
  have pz := pu.trans_le hx
  have est (r : Fin m) : ‖b r * (∏ t, w t ^ p r t) * z ^ (q r).val‖ ≤
      ‖b r‖ * (U * ‖z‖^D) := by
    rw [norm_mul,norm_mul,norm_prod,norm_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have prod : (∏ t, ‖w t ^ p r t‖) ≤ U ^ (∑ t, p r t) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro t _
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_le_pi_norm w t).trans (by dsimp [U]; linarith)
    exact (mul_le_mul_of_nonneg_right prod (by positivity)).trans
      (power_budget hu hx (Nat.le_of_lt_succ (q r).isLt)
        ((Nat.add_comm _ _).le.trans (deg r)))
  have total : ‖z‖^(D+1) ≤ (∑ r, ‖b r‖)*(U*‖z‖^D) := by
    rw [← norm_pow,hz,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => est r))
  change (1+∑ r, ‖b r‖)*U < ‖z‖ at hn
  rw [pow_succ] at total
  linarith only [total,mul_lt_mul_of_pos_right hn (pow_pos pz D),mul_pos pu (pow_pos pz D)]

lemma all_embeddings {n m : ℕ} (b : Fin (n+1) → Fin m → integralClosure ℤ ℂ) :
    (Set.range fun σ : integralClosure ℤ ℂ →+* ℂ => fun l r => σ (b l r)).Finite := by
  have fin := Set.Finite.pi' (fun l => Set.Finite.pi' (fun r => conjugate_values (b l r)))
  apply fin.subset
  rintro _ ⟨σ,rfl⟩ l r
  exact ⟨σ,rfl⟩

lemma finite_bound {ι : Type} [Finite ι] (g : ι → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, g i ≤ M := by
  obtain ⟨M,hM⟩ := (Set.finite_range g).bddAbove
  exact ⟨max 1 M,le_max_left _ _, fun i => (hM ⟨i,rfl⟩).trans (le_max_right _ _)⟩

-- The two real conjugates of sqrt(2) - 1 have norms on opposite sides of one.
-- Its powers give fine meshes at the chosen place and avoid finite exceptional
-- sets at every place simultaneously.
lemma small_generator :
    ∃ a : integralClosure ℤ ℂ,
    0 < ‖(a:ℂ)‖ ∧ ‖(a:ℂ)‖ < 1 ∧
      ∀ σ : integralClosure ℤ ℂ →+* ℂ, Function.Injective (fun t : ℕ => σ a ^ t) := by
  let r : ℝ := Real.sqrt 2
  have pr : 0 ≤ r := Real.sqrt_nonneg _
  have sr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ar : 1 < r := by nlinarith
  have br : r < 2 := by nlinarith
  have cr : (r:ℂ) ^ 2 = 2 := by exact_mod_cast sr
  have ir : IsIntegral ℤ (r:ℂ) := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    rw [cr]
    exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℂ) 2)
  let a : integralClosure ℤ ℂ := ⟨(r:ℂ)-1,ir.sub isIntegral_one⟩
  have na : ‖(a:ℂ)‖ = r-1 := by
    change ‖(r:ℂ)-1‖ = r-1
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ar)]
  refine ⟨a,by rw [na];linarith,by rw [na];linarith,?_⟩
  intro σ
  have ha : (a+1)^2 = 2 := by
    apply Subtype.ext
    change ((r:ℂ)-1+1)^2 = 2
    rw [sub_add_cancel,cr]
  have hs := congrArg σ ha
  simp only [map_pow,map_add,map_one,map_ofNat] at hs
  have norm : (0 < ‖σ a‖ ∧ ‖σ a‖ < 1) ∨ 1 < ‖σ a‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans cr.symm) with hp|hp
    · have hp' : σ a = (r:ℂ)-1 := eq_sub_of_add_eq hp
      left
      rw [hp']
      change 0 < ‖(a:ℂ)‖ ∧ ‖(a:ℂ)‖ < 1
      rw [na]
      constructor <;> linarith
    · have hp' : σ a = -(r:ℂ)-1 := eq_sub_of_add_eq hp
      right
      rw [hp',← Complex.ofReal_neg,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : -r-1 < 0)]
      linarith
  intro i j e
  have hh := congrArg (fun z : ℂ => ‖z‖) e
  simp only [norm_pow] at hh
  rcases norm with h | h
  · exact (pow_right_strictAnti₀ h.1 h.2).injective hh
  · exact (pow_right_strictMono₀ h).injective hh

lemma gaussian_near (x : ℂ) :
    ∃ w : integralClosure ℤ ℂ, ‖x - (w:ℂ)‖ ≤ 1 := by
  have hI : IsIntegral ℤ Complex.I := by
    apply IsIntegral.of_pow (n:=2) (by norm_num)
    rw [Complex.I_sq]
    exact isIntegral_one.neg
  let a := round x.re
  let b := round x.im
  let w : integralClosure ℤ ℂ := ⟨(a:ℂ) + (b:ℂ) * Complex.I,
    (isIntegral_intCast _).add ((isIntegral_intCast _).mul hI)⟩
  refine ⟨w,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |(x - ((a:ℂ) + (b:ℂ) * Complex.I)).re| +
    |(x - ((a:ℂ) + (b:ℂ) * Complex.I)).im| ≤ 1
  simp [a,b]
  linarith only [abs_sub_round x.re,abs_sub_round x.im]

lemma dense_integral (x : ℂ) {ε : ℝ} (pe : 0 < ε) :
    ∃ w : integralClosure ℤ ℂ, dist (w:ℂ) x < ε := by
  obtain ⟨a,pa,ha,_⟩ := small_generator
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pe ha
  let t := a ^ n
  have bt : ‖(t:ℂ)‖ = ‖(a:ℂ)‖ ^ n := norm_pow _ _
  have nt : (t:ℂ) ≠ 0 := norm_pos_iff.mp (bt.symm ▸ pow_pos pa n)
  obtain ⟨w,hw⟩ := gaussian_near (x / (t:ℂ))
  refine ⟨w*t,?_⟩
  rw [dist_comm,dist_eq_norm]
  change ‖x-(w:ℂ)*(t:ℂ)‖ < ε
  rw [show x-(w:ℂ)*(t:ℂ) = (x/(t:ℂ)-(w:ℂ))*(t:ℂ) by rw [sub_mul,div_mul_cancel₀ _ nt]]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt (bt.trans_lt hn)

-- Critical values are computed on each coordinate of each integral grid fiber.
lemma critical_values {m D : ℕ} (q : Fin m → Fin (D+1)) (c : Fin m → ℂ) :
    ∃ s : Set ℂ, s.Finite ∧ ∀ u ∉ s, ∀ z : ℂ,
      z^(D+1) = u + ∑ i, c i * z ^ (q i).val →
      ((D:ℂ)+1)*z^D ≠ ∑ i, c i * (q i).val * z ^ ((q i).val-1) := by
  let t : ℂ[X] := ∑ r, C (c r) * X ^ (q r).val
  have ht : t.natDegree ≤ D := natDegree_sum_le_of_forall_le _ _
    (fun r _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (q r).isLt))
  let f : ℂ[X] := X^(D+1) - t
  have hd : t.natDegree < (X^(D+1):ℂ[X]).natDegree := by rw [natDegree_X_pow]; omega
  have df : derivative f ≠ 0 := by
    rw [derivative_ne_zero,show f.natDegree = D+1 from
      (natDegree_sub_eq_left_of_natDegree_lt hd).trans (natDegree_X_pow _)]
    omega
  let s := {x | (derivative f).IsRoot x}
  have fs : s.Finite := finite_setOfPred_isRoot df
  refine ⟨(fun z => f.eval z) '' s,fs.image _,?_⟩
  intro u hu z he hdv
  apply hu
  refine ⟨z,?_,?_⟩
  · change (derivative f).eval z = 0
    simp only [f,t,map_sub,derivative_X_pow,derivative_sum,derivative_C_mul,eval_sub,eval_mul,
      eval_C,eval_pow,eval_X,eval_finsetSum,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      ← mul_assoc]
    exact sub_eq_zero.mpr hdv
  · simp only [f,t,eval_sub,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C]
    rw [he,add_sub_cancel_right]

lemma avoid_critical (s : Set ℂ) (fs : s.Finite) {ε : ℝ} (pe : 0 < ε) :
    ∃ w : integralClosure ℤ ℂ, ‖(w:ℂ)‖ < ε ∧ ∀ σ : integralClosure ℤ ℂ →+* ℂ, σ w ∉ s := by
  obtain ⟨a,pa,ha,inj⟩ := small_generator
  let g := fun σ : integralClosure ℤ ℂ →+* ℂ => σ a
  let bad := ⋃ z ∈ Set.range g, (fun n : ℕ => z ^ n) ⁻¹' s
  have fin : bad.Finite := by
    refine (conjugate_values a).biUnion ?_
    rintro _ ⟨σ,rfl⟩
    exact fs.preimage (inj σ).injOn
  obtain ⟨K,hK⟩ := fin.bddAbove
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pe ha
  let N := n + K + 1
  refine ⟨a^N,?_,?_⟩
  · change ‖(a:ℂ)^N‖ < ε
    rw [norm_pow]
    exact ((pow_right_strictAnti₀ pa ha) (by dsimp [N];omega : n < N)).trans hn
  intro σ mem
  rw [map_pow] at mem
  have inbad : N ∈ bad := Set.mem_iUnion₂.mpr ⟨σ a,⟨σ,rfl⟩,mem⟩
  have le : N ≤ K := hK inbad
  dsimp [N] at le
  omega

-- Shift the constant coefficient after all other coefficients are fixed.
-- The same shift works for every coordinate and every ring map.
lemma perturb_coeffs (n k D m N : ℕ) (q : Fin m → Fin (D+1)) (p : Fin m → Fin k → ℕ)
    (a : Fin (n+1) → Fin m → ℂ) (v : Fin N → Fin k → ℂ) (y : Fin N → Fin (n+1) → ℂ)
    (eq : ∀ i l, (y i l)^(D+1) =
       ∑ r, a l r * (∏ t, v i t ^ p r t) * y i l ^ (q r).val)
    (ε : ℝ) (pe : 0 < ε) :
    let O := ↥(integralClosure ℤ ℂ)
    ∃ b : Fin (n+1) → Fin (m+1) → O,
    let q' : Fin (m+1) → Fin (D+1) := Fin.cons 0 q
    let p' : Fin (m+1) → Fin k → ℕ := Fin.cons (fun _ => (0:ℕ)) p
    (∀ i l, ‖y i l^(D+1) -
      ∑ r, (b l r : ℂ) * (∏ t, v i t ^ p' r t) * y i l ^ (q' r).val‖
        < ε^(D+1)) ∧
    ∀ (σ : O →+* ℂ) (l : Fin (n+1)) (g : Fin k → Fin 32) (z : ℂ),
      let c := fun r => σ (b l r) * ∏ t, ((g t).val:ℂ) ^ p' r t
      z^(D+1) = ∑ r, c r * z ^ (q' r).val →
      ((D:ℂ)+1)*z^D ≠ ∑ r, c r * (q' r).val * z ^ ((q' r).val-1) := by

  intro O
  let f := fun (i : Fin N) (l : Fin (n+1)) (w : Fin (n+1) → Fin m → ℂ) =>
    ‖y i l^(D+1) - ∑ r, w l r * (∏ t, v i t ^ p r t) * y i l ^ (q r).val‖
  have ph : 0 < ε^(D+1)/2 := by positivity
  have h : ∀ᶠ w in 𝓝 a, ∀ i l, f i l w < ε^(D+1)/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    have cont : Continuous (f i l) := by unfold f; fun_prop
    have ha : f i l a < ε^(D+1)/2 := by
      unfold f
      rw [eq i l,sub_self,norm_zero]
      exact ph
    exact cont.continuousAt.eventually (gt_mem_nhds ha)
  obtain ⟨ρ,pr,hr⟩ := Metric.eventually_nhds_iff.mp h
  choose b hb using fun l r => dense_integral (a l r) pr
  have near : dist (fun l r => (b l r:ℂ)) a < ρ :=
    (dist_pi_lt_iff pr).mpr fun l => (dist_pi_lt_iff pr).mpr fun r => hb l r
  let img := fun σ : O →+* ℂ => fun l r => σ (b l r)
  let R := ↥(Set.range img)
  let _ : Finite R := all_embeddings b
  let coeff := fun (t : R) (l : Fin (n+1)) (g : Fin k → Fin 32) (r : Fin m) =>
    t.val l r * ∏ j, ((g j).val:ℂ) ^ p r j
  choose bad fb good using fun t l g => critical_values q (coeff t l g)
  let s := ⋃ t, ⋃ l, ⋃ g, bad t l g
  have fs : s.Finite := Set.finite_iUnion fun t => Set.finite_iUnion fun l =>
    Set.finite_iUnion fun g => fb t l g
  obtain ⟨w,hw,avoid⟩ := avoid_critical s fs ph
  refine ⟨fun l => Fin.cons w (b l),?_,?_⟩
  · intro i l
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,
      Finset.prod_const_one,mul_one]
    rw [add_comm (w:ℂ),← sub_sub]
    have h₀ := hr near i l
    unfold f at h₀
    apply lt_of_le_of_lt (norm_sub_le _ _)
    exact (add_lt_add h₀ hw).trans_eq (add_halves _)
  intro σ l g z c he
  let t : R := ⟨img σ,σ,rfl⟩
  have no : σ w ∉ bad t l g := fun mem => avoid σ
    (Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨g,mem⟩⟩⟩)
  simp only [c,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,
    Finset.prod_const_one,mul_one,Nat.cast_zero,mul_zero,zero_mul,zero_add] at he ⊢
  exact good t l g _ no z he

-- The roots over the integral inputs need not lie on compatible branches.
lemma nearby_roots {k n m D N : ℕ} (q : Fin m → Fin (D+1)) (p : Fin m → Fin k → ℕ)
    (b : Fin (n+1) → Fin m → integralClosure ℤ ℂ) (v : Fin N → Fin k → ℂ)
    (y : Fin N → Fin (n+1) → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (approx : ∀ i l, ‖y i l^(D+1) -
      ∑ r, (b l r : ℂ) * (∏ t, v i t ^ p r t) * y i l ^ (q r).val‖ < δ^(D+1)) :
    let O := ↥(integralClosure ℤ ℂ)
    ∃ ρ : ℝ, 0 < ρ ∧
    ∀ u : Fin N → Fin k → O, (∀ i t, ‖(u i t : ℂ) - v i t‖ < ρ) →
      ∃ z : Fin N → Fin (n+1) → O, (∀ i l, ‖(z i l:ℂ)-y i l‖ < δ) ∧
        ∀ i l, z i l^(D+1) =
          ∑ r, b l r * (∏ t, u i t ^ p r t) * z i l ^ (q r).val := by
  intro O
  let f := fun (i : Fin N) (l : Fin (n+1)) (w : Fin N → Fin k → ℂ) =>
    ‖y i l^(D+1) - ∑ r, (b l r : ℂ) * (∏ t, w i t ^ p r t) * y i l ^ (q r).val‖
  have h : ∀ᶠ w in 𝓝 v, ∀ i l, f i l w < δ^(D+1) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    have cont : Continuous (f i l) := by unfold f; fun_prop
    exact cont.continuousAt.eventually (gt_mem_nhds (show f i l v < _ from approx i l))
  obtain ⟨ρ,pr,hr⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ρ,pr,?_⟩
  intro u hu
  let φ : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  let w := fun i t => φ (u i t)
  have near : dist w v < ρ := by
    refine (dist_pi_lt_iff pr).mpr fun i => (dist_pi_lt_iff pr).mpr fun t => ?_
    rw [dist_eq_norm]
    exact hu i t
  let c := fun i l r => b l r * ∏ t, u i t ^ p r t
  have small (i : Fin N) (l : Fin (n+1)) :
      ‖y i l^(D+1) - ∑ r, φ (c i l r) * y i l ^ (q r).val‖ < δ^(D+1) := by
    simp only [c,map_mul,map_prod,map_pow]
    exact hr near i l
  choose z close root using fun i l => scalar_lift q (c i l) hδ (small i l)
  exact ⟨z,close,root⟩

-- A sample can meet at most one grid neighborhood. This makes the label
-- independent of the grid point in the conclusion.
lemma choose_label {J k : ℕ} (pj : 0 < J) (w : Fin k → ℂ) {M : ℝ} (hm : 3 ≤ M)
    (P : Fin J → (Fin k → Fin 32) → Prop)
    (h : ∀ g : Fin k → Fin 32, ‖fun a => w a - ((g a).val:ℂ)‖ ≤ M⁻¹ → ∃ j, P j g) :
    ∃ j, ∀ g : Fin k → Fin 32, ‖fun a => w a - ((g a).val:ℂ)‖ ≤ M⁻¹ → P j g := by
  by_cases near : ∃ g : Fin k → Fin 32, ‖fun a => w a - ((g a).val:ℂ)‖ ≤ M⁻¹
  · obtain ⟨g,hg⟩ := near
    obtain ⟨j,hj⟩ := h g hg
    refine ⟨j,?_⟩
    intro f hf
    have b : M⁻¹ ≤ 1/3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hm
    have eq : f = g := by
      funext a
      exact grid_unique ((norm_le_pi_norm _ a).trans (hf.trans b))
        ((norm_le_pi_norm _ a).trans (hg.trans b))
    exact eq.symm ▸ hj
  · exact ⟨⟨0,pj⟩,fun g hg => (near ⟨g,hg⟩).elim⟩

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1.H1 := by
  intro geo localg n d X hx k hd hk
  obtain ⟨D,draw⟩ := geo n d X hx k hd hk
  obtain ⟨J,pJ,atlas⟩ := localg n k D
  refine ⟨J,pJ,?_⟩
  intro F hf
  obtain ⟨N,m,x,v,y,c,a,q,p,pts,hit,eq,deg,root⟩ := draw F hf
  refine ⟨N,x,pts,hit,?_⟩
  intro ε pe O
  obtain ⟨H,hH,bH⟩ := finite_bound (fun i : Fin N => ‖c i‖)
  have pH := one_pos.trans_le hH
  have pd := div_pos pe pH
  obtain ⟨b,res,regular⟩ := perturb_coeffs n k D m N q p a v y root (ε/H) pd
  let q' : Fin (m+1) → Fin (D+1) := Fin.cons 0 q
  let p' : Fin (m+1) → Fin k → ℕ := Fin.cons (fun _ => (0:ℕ)) p
  have deg' : ∀ r, (q' r).val + ∑ t, p' r t ≤ D+1 := by
    intro r
    cases r using Fin.cases with
    | zero => simp [q',p']
    | succ r => simpa only [q',p',Fin.cons_succ] using deg r
  obtain ⟨ρ,pr,select⟩ := nearby_roots q' p' b v y pd res
  let img := fun σ : O →+* ℂ => fun l r => σ (b l r)
  let R := ↥(Set.range img)
  let _ : Finite R := all_embeddings b
  let rep := fun t : R => Classical.choose t.property
  have ev (t : R) : img (rep t) = t.val := Classical.choose_spec t.property
  choose U dim hc using fun t : R => atlas (m+1) q' p' (img (rep t)) (regular (rep t))
  obtain ⟨B,hB,bU⟩ := finite_bound U
  obtain ⟨C,hC,bC⟩ := finite_bound (fun t : R × Fin (n+1) => 1 + ∑ r, ‖t.1.val t.2 r‖)
  let M := max 3 (max ρ⁻¹ (max B C))
  have m3 : 3 ≤ M := le_max_left _ _
  have m1 : 1 ≤ M := by linarith only [m3]
  have mr : M⁻¹ ≤ ρ := (inv_le_comm₀ (one_pos.trans_le m1) pr).mpr
    ((le_max_left _ _).trans (le_max_right _ _))
  have mbc : max B C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨v,M,m1,?_⟩
  intro u hu
  obtain ⟨z,close,eqz⟩ := select u (fun i t => (hu i t).trans_le mr)
  refine ⟨z,c,?_,?_⟩
  · intro i j l
    rw [← eq i j l,← mul_sub,norm_mul]
    calc
      _ ≤ H * (ε/H) := mul_le_mul ((norm_le_pi_norm (c i) j).trans (bH i))
        (close i l).le (norm_nonneg _) pH.le
      _ = ε := by field_simp
  intro σ w
  let t : R := ⟨img σ,σ,rfl⟩
  have eqσ (i : Fin N) (l : Fin (n+1)) :
      σ (z i l)^(D+1) = ∑ r, t.val l r * (∏ a, w i a ^ p' r a) * σ (z i l) ^ (q' r).val := by
    have hs := congrArg σ (eqz i l)
    simp only [map_pow,map_sum,map_mul,map_prod] at hs
    exact hs
  constructor
  · intro i l
    apply le_trans (growth deg' (t.val l) (w i) _ (eqσ i l))
    exact mul_le_mul_of_nonneg_right ((bC (t,l)).trans ((le_max_right _ _).trans mbc))
      (by positivity)
  have ch := hc t
  rw [ev t] at ch
  obtain ⟨hUt,d₀,L,A,h,bnd,models⟩ := ch
  have um : U t ≤ M := (bU t).trans ((le_max_left _ _).trans mbc)
  let V := Fin (dim t) → ℂ
  let PropAt := fun (i : Fin N) (j : Fin J) (g : Fin k → Fin 32) =>
    let s := fun a => w i a - ((g a).val:ℂ)
    ∃ y : V, ‖y‖ ≤ M * ‖s‖ ∧ y = L j s + A j y y ∧
      ∀ l, σ (z i l) = d₀ j l + y (h l)
  have near (i : Fin N) (g : Fin k → Fin 32)
      (hg : ‖fun a => w i a - ((g a).val:ℂ)‖ ≤ M⁻¹) : ∃ j, PropAt i j g := by
    obtain ⟨j,y,by',hy⟩ := models (w i) (fun l => σ (z i l)) (eqσ i) g
      (hg.trans (inv_anti₀ (one_pos.trans_le hUt) um))
    exact ⟨j,y,by'.trans (mul_le_mul_of_nonneg_right um (norm_nonneg _)),hy⟩
  choose label use using fun i => choose_label pJ (w i) m3 (PropAt i) (near i)
  refine ⟨dim t,label,d₀,L,A,h,?_,use⟩
  intro j
  obtain ⟨a₁,a₂,a₃⟩ := bnd j
  exact ⟨a₁.trans um,a₂.trans um,a₃.trans um⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1
