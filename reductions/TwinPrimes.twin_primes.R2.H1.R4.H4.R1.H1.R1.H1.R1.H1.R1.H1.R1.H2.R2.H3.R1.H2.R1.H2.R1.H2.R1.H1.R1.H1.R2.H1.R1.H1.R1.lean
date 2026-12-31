import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform

namespace H4TypeIII.StrictPhysicalWindow

theorem physical_window_from_compact
    (compact : ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
  9≤x→144≤F→1≤N→1≤Q→1≤R→1≤D→Q/F≤Q→Q≤F*Q→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  F^6≤E→16*F^5≤E→2*E≤N→E^2*Q^2*R≤x→256*E^6≤x→E^5*Q^2≤x→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
  ∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,0<n∧n≤U)→(∀ s∈S,0<s∧s≤U)→(∀ h∈H,h.natAbs≤U)→
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))) :
∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;
  let F:=x^e;
  x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)) := by
  classical
  obtain ⟨K,hK,hCompact⟩ := compact
  refine ⟨K,hK,?_⟩
  have hη : (0:ℝ)<1/2000000/100 := by norm_num
  filter_upwards [eventually_ge_atTop (9:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop 256] with x hx hFx
  intro N Q R D e F hN hQ hR hD hDQR hdg hreg hexc d hd hdF P S I J H hP hS hH hI hJ T hT w W hW hw
  have hx₁ : 1≤x := by linarith only [hx]
  have hx₀ : 0<x := by linarith only [hx]
  have hF : 256≤F := hFx
  have hF₁ : 1≤F := by linarith only [hF]
  have hF₀ : 0≤F := zero_le_one.trans hF₁
  let E := x^(7*e)
  have hpow (u:ℝ) (n:ℕ) : (x^u)^n=x^(u*(n:ℝ)) := by
    rw [Real.rpow_mul_natCast hx₀.le]
  have hEF : E=F^7 := by
    change x^(7*e)=(x^e)^7
    rw [hpow]
    congr 1
    push_cast
    ring
  have hN₁ : 1≤N := by
    refine le_trans ?_ hN
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx₁
      (show (0:ℝ)≤8*e by norm_num [e])
  have hNpos : 0 < N := zero_lt_one.trans_le hN₁
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hFpos : 0 < F := zero_lt_one.trans_le hF₁
  have hF6 : F^6≤E := by
    rw [hEF]
    exact pow_le_pow_right₀ hF₁ (by decide : (6:ℕ)≤7)
  have hAE : 16*F^5≤E := calc
    _ ≤ F*F^5 := mul_le_mul_of_nonneg_right (by linarith only [hF]) (by positivity)
    _ = F^6 := by ring
    _ ≤ _ := hF6
  have hEN : 2*E≤N := calc
    _ ≤ F*E := mul_le_mul_of_nonneg_right (by linarith only [hF]) (by positivity)
    _ = x^(8*e) := by
      rw [hEF,show F*F^7=F^8 by ring]
      change (x^e)^8=x^(8*e)
      rw [hpow]
      congr 1
      push_cast
      ring
    _ ≤ _ := hN
  have hDiag : E^2*Q^2*R≤x := calc
    _ = E^2*(Q^2*R) := by ring
    _ ≤ E^2*x^(1-1/320:ℝ) := mul_le_mul_of_nonneg_left hdg (by positivity)
    _ = x^((7*e)*2+(1-1/320:ℝ)) := by
      dsimp only [E]
      rw [hpow,←Real.rpow_add hx₀]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (show (7*e)*2+(1-1/320:ℝ)≤1 by norm_num [e])
  have hSaveX : 256*E^6≤x := calc
    _ ≤ F*E^6 := mul_le_mul_of_nonneg_right hF (by positivity)
    _ = x^(e+(7*e)*6) := by
      dsimp only [F,E]
      rw [hpow,←Real.rpow_add hx₀]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (show e+(7*e)*6≤1 by norm_num [e])
  have hSaveQ : E^5*Q^2≤x := calc
    _ ≤ E^5*(Q^2*R) := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (sq_nonneg Q) hR) (by positivity)
    _ ≤ E^5*x^(1-1/320:ℝ) := mul_le_mul_of_nonneg_left hdg (by positivity)
    _ = x^((7*e)*5+(1-1/320:ℝ)) := by
      dsimp only [E]
      rw [hpow,←Real.rpow_add hx₀]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (show (7*e)*5+(1-1/320:ℝ)≤1 by norm_num [e])
  have hgap : x^(1-1/320:ℝ)≤x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
      (show (1-1/320:ℝ)≤1 by norm_num)
  have hQR : Q^2*R≤x := hdg.trans hgap
  have hQ₂ : Q≤Q^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hQ) (by linarith : 0≤Q)]
  have hQx : Q≤x := hQ₂.trans ((le_mul_of_one_le_right (sq_nonneg Q) hR).trans hQR)
  have hRx : R≤x := (le_mul_of_one_le_left (by linarith only [hR]) (one_le_pow₀ hQ)).trans hQR
  have hNRreg : (N*R)^(5/2:ℝ)≤x := by
    rw [Real.mul_rpow (by linarith only [hN₁]) (by linarith only [hR])]
    calc
      _ ≤ (N^(5/2:ℝ)*R^(5/2:ℝ))*Q := le_mul_of_one_le_right (by positivity) hQ
      _ = N^(5/2:ℝ)*Q*R^(5/2:ℝ) := by ring
      _ ≤ x := hreg.trans hgap
  have hNR : N*R≤x := by
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hN₁ hR)
      (show (1:ℝ)≤5/2 by norm_num)
    rw [Real.rpow_one] at h
    exact h.trans hNRreg
  have hNx : N≤x := (le_mul_of_one_le_right (by linarith only [hN₁]) hR).trans hNR
  have hFx' : F≤x := by
    simpa only [F,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
      (show e≤1 by norm_num [e])
  have hx₂ : x≤x^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx₁) hx₀.le]
  have hcap : ∀ z:ℝ,0≤z→z≤x→F*z≤x^2 := by
    intro z hz hzx
    exact (mul_le_mul hFx' hzx hz hx₀.le).trans_eq (by ring)
  have hHgt : ∀ h∈H,(h.natAbs:ℝ)≤x^2 := by
    intro h hh
    have Hh := hH h hh
    have hdv : Q^2*R/x≤1 := (div_le_iff₀ hx₀).mpr (by simpa only [one_mul] using hQR)
    have hInside : N*Q^2*R^2/x≤x := calc
      _ = (N*R)*(Q^2*R/x) := by ring
      _ ≤ N*R := mul_le_of_le_one_right (by positivity) hdv
      _ ≤ x := hNR
    have habs : (h.natAbs:ℝ)=|(h:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [habs]
    exact Hh.trans (hcap _ (by positivity) hInside)
  let U := ⌈x^2⌉₊
  have hU : x^2≤(U:ℝ) := Nat.le_ceil _
  have hUc : (U:ℝ)≤x^3 := calc
    _ ≤ x^2+1 := (Nat.ceil_lt_add_one (sq_nonneg x)).le
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show (2:ℝ)≤x by linarith only [hx]) (sq_nonneg x)
      nlinarith only [h,hx₂,hx₁]
  have hU₁ : 1≤U := by exact_mod_cast (show (1:ℝ)≤U by linarith only [hU,hx₂,hx₁])
  have hPU (n:ℕ) (hn:n∈P) : 0<n∧n≤U := by
    obtain ⟨hlo,hhi⟩ := hP n hn
    exact ⟨Nat.cast_pos.mp ((div_pos (by positivity) (by positivity)).trans_le hlo),
      Nat.cast_le.mp (hhi.trans ((hcap N (by positivity) hNx).trans hU))⟩
  have hSU (n:ℕ) (hn:n∈S) : 0<n∧n≤U := by
    obtain ⟨hlo,hhi⟩ := hS n hn
    exact ⟨Nat.cast_pos.mp ((div_pos (by positivity) (by positivity)).trans_le hlo),
      Nat.cast_le.mp (hhi.trans ((hcap R (by positivity) hRx).trans hU))⟩
  have hHU (h:ℤ) (hh:h∈H) : h.natAbs≤U := Nat.cast_le.mp ((hHgt h hh).trans hU)
  exact hCompact x N Q R D hx ((by norm_num : (144 : ℝ) ≤ 256).trans hFx) hN₁ hQ hR hD
    (div_le_self (by positivity) hF₁) (le_mul_of_one_le_left (by positivity) hF₁)
    hDQR hF6 hAE hEN hDiag hSaveX hSaveQ hdg hreg hexc d U hd hdF
    (Nat.cast_le.mp (hdF.trans (hFx'.trans (hx₂.trans hU)))) hU₁ hUc
    (hNx.trans (hx₂.trans hU)) (hRx.trans (hx₂.trans hU)) (hQx.trans (hx₂.trans hU))
    P S I J H hPU hSU hHU hP hS hH hI hJ T hT w W hW hw

end H4TypeIII.StrictPhysicalWindow


open scoped ContDiff
namespace H4TypeIII.StrictPhysicalBump

private theorem dyadic_subset {A : ℝ} (hA : 1 ≤ A) {I : Finset ℕ}
    (hI : ∀ i ∈ I, (i:ℝ) ∈ Set.Icc A (2*A)) :
    I ⊆ Icc ⌈A/2⌉₊ ⌊3*A⌋₊ := by
  intro i hi
  obtain ⟨hl,hr⟩ := hI i hi
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [hl,hA]),
    Nat.le_floor (by linarith only [hr,hA])⟩

private theorem dyadic_value {g : ℝ → ℝ}
    (hOne : ∀ u ∈ Set.Icc (1:ℝ) 2, g u = 1) {A : ℝ} (hA : 1 ≤ A)
    {i : ℕ} (hi : (i:ℝ) ∈ Set.Icc A (2*A)) : g ((i:ℝ)/A) = 1 := by
  have hA₀ := zero_lt_one.trans_le hA
  exact hOne _ ⟨(le_div_iff₀ hA₀).mpr (by simpa only [one_mul] using hi.1),
    (div_le_iff₀ hA₀).mpr hi.2⟩

private theorem rectangle_sum_le {I I' J J' : Finset ℕ} (hI : I ⊆ I') (hJ : J ⊆ J')
    (a b : ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ k, 0 ≤ b k) (hf : ∀ r k, 0 ≤ f r k)
    (ha' : ∀ r∈I, a r = 1) (hb' : ∀ k∈J, b k = 1) :
    (∑ r∈I,∑ k∈J,f r k) ≤ ∑ r∈I',∑ k∈J',a r*b k*f r k := by
  have hTerm (r k : ℕ) : 0 ≤ a r*b k*f r k :=
    mul_nonneg (mul_nonneg (ha r) (hb k)) (hf r k)
  calc
    _ = ∑ r∈I,∑ k∈J,a r*b k*f r k := by
      refine sum_congr rfl fun r hr => sum_congr rfl fun k hk => ?_
      rw [ha' r hr,hb' k hk,one_mul,one_mul]
    _ ≤ ∑ r∈I,∑ k∈J',a r*b k*f r k :=
      sum_le_sum fun r _ => sum_le_sum_of_subset_of_nonneg hJ (fun k _ _ => hTerm r k)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hI (fun r _ _ => sum_nonneg fun k _ => hTerm r k)

theorem compact_physical_bump_majorization
    (smooth : let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
  ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
  9≤x→144≤F→1≤N→1≤Q→1≤R→1≤D→Q/F≤Q→Q≤F*Q→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  F^6≤E→16*F^5≤E→2*E≤N→E^2*Q^2*R≤x→256*E^6≤x→E^5*Q^2≤x→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
  ∀ (P S:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,0<n∧n≤U)→(∀ s∈S,0<s∧s≤U)→(∀ h∈H,h.natAbs≤U)→
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)))
    (bump : let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
  (∀ u:ℝ,0≤g u) ∧ (∀ u∈Set.Icc (1:ℝ) 2,g u=1)) :
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
  9≤x→144≤F→1≤N→1≤Q→1≤R→1≤D→Q/F≤Q→Q≤F*Q→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  F^6≤E→16*F^5≤E→2*E≤N→E^2*Q^2*R≤x→256*E^6≤x→E^5*Q^2≤x→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
  ∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,0<n∧n≤U)→(∀ s∈S,0<s∧s≤U)→(∀ h∈H,h.natAbs≤U)→
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)) := by
  let g : ℝ → ℝ := (⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ))
  obtain ⟨hUnit,hOne⟩ := bump
  obtain ⟨K,hK,hSmooth⟩ := smooth
  refine ⟨K,hK,?_⟩
  intro x N Q R D e F E hx hF hN hQ hR hD hCQ hQC hDQR hFE hAE hEN hDiag₀ hSaveX hSaveQ
    hDiag hReg hExc d U hd hdF hdU hU hUx hNU hRU hQU P S I J H hPU hSU hHU hP hS hH hI hJ
    T hT w W hW hw
  let f (r k : ℕ) : ℝ := ∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
     if u.Coprime v then w n z*fourier 1
       (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
     else 0‖^2
  have hs := rectangle_sum_le (dyadic_subset hQ hI) (dyadic_subset hD hJ)
    (fun r => g ((r:ℝ)/Q)) (fun k => g ((k:ℝ)/D)) f
    (fun r => hUnit ((r:ℝ)/Q)) (fun k => hUnit ((k:ℝ)/D)) (fun r k => sum_nonneg fun n _ => sq_nonneg _)
    (fun r hr => dyadic_value hOne hQ (hI r hr)) (fun k hk => dyadic_value hOne hD (hJ k hk))
  exact hs.trans (hSmooth x N Q R D hx hF hN hQ hR hD hCQ hQC hDQR hFE hAE hEN hDiag₀
    hSaveX hSaveQ hDiag hReg hExc d U hd hdF hdU hU hUx hNU hRU hQU P S H
    hPU hSU hHU hP hS hH T hT w W hW hw)

theorem physical_from_smooth_dyads
    (smooth : let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
  ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
  9≤x→144≤F→1≤N→1≤Q→1≤R→1≤D→Q/F≤Q→Q≤F*Q→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  F^6≤E→16*F^5≤E→2*E≤N→E^2*Q^2*R≤x→256*E^6≤x→E^5*Q^2≤x→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
  ∀ (P S:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,0<n∧n≤U)→(∀ s∈S,0<s∧s≤U)→(∀ h∈H,h.natAbs≤U)→
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)))
    (bump : let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
  (∀ u:ℝ,0≤g u) ∧ (∀ u∈Set.Icc (1:ℝ) 2,g u=1)) :
    ∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;
  let F:=x^e;
  x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)) :=
  H4TypeIII.StrictPhysicalWindow.physical_window_from_compact
    (compact_physical_bump_majorization smooth bump)

theorem dyadic_bump_flat_exact :
    let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
  (∀ u:ℝ,0≤g u) ∧ (∀ u∈Set.Icc (1:ℝ) 2,g u=1) := by
  let g : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  change (∀ u:ℝ,0≤g u)∧(∀ u∈Set.Icc (1:ℝ) 2,g u=1)
  constructor
  · intro u
    exact g.nonneg
  · intro u hu
    apply g.one_of_mem_closedBall
    change |u-3/2|≤1/2
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2]

end H4TypeIII.StrictPhysicalBump

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∃N,∀b,Nat.find (σ e b)≤N)→
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤N→1≤Q→1≤R→1≤D→Q/F≤Q→Q≤F*Q→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    F^6≤E→16*F^5≤E→2*E≤N→E^2*Q^2*R≤x→256*E^6≤x→E^5*Q^2≤x→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
    ∀ (P S:Finset ℕ)(H:Finset ℤ),
    (∀ n∈P,0<n∧n≤U)→(∀ s∈S,0<s∧s≤U)→(∀ h∈H,h.natAbs≤U)→
    (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
    (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))

def H2 : Prop :=
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    (∀ u:ℝ,0≤g u) ∧ (∀ u∈Set.Icc (1:ℝ) 2,g u=1)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro step1 step2 hTaylor
  exact H4TypeIII.StrictPhysicalBump.physical_from_smooth_dyads (step1 hTaylor) step2
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1
