import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib


open Finset Real
open scoped Classical BigOperators ContDiff FourierTransform

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem exactSmooth_of_projected_support : (
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    2*E≤N→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
    ∀ P:Finset ℕ,
    (∀ n∈P,n≤U∧(n:ℝ)∈Set.Icc (N/F) (F*N))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,let (m,s,h):=z;
      m∈P∧s≤U∧(s:ℝ)∈Set.Icc (R/F) (F*R)∧h.natAbs≤U∧|(h:ℝ)|≤F*(N*Q^2*R^2/x)∧h≠0∧(n:ℤ)≠m∧IsCoprime (m:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
) → (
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
) := by
  intro hs
  rcases hs with ⟨K,hK,h⟩
  refine ⟨K,hK,?_⟩
  intro x N Q R D e F E hx hF hN hQ hR hD hl hh hDQR hFE hAE hEN hDiag hX hSave
    hDiag' hReg hExc d U hd hdF hdU hU hu hn hr hq P S H hPu hSu hHu hP hS hH T hT wt W hW hw
  refine h x N Q R D hx hF hQ hR hD hDQR hEN hDiag' hReg hExc d U hd hdF hdU hU hu hn hr hq P
    (fun n hn => ⟨(hPu n hn).2,hP n hn⟩) T ?_ wt W hW hw
  intro n hn z hz
  obtain ⟨hm,hs,hh,h0,hnm,hcop⟩ := hT n hn z hz
  exact ⟨hm,(hSu z.2.1 hs).2,hS _ hs,hHu _ hh,hH _ hh,h0,hnm,hcop⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem projected_support_of_exactSmooth : (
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
) → (
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    2*E≤N→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
    ∀ P:Finset ℕ,
    (∀ n∈P,n≤U∧(n:ℝ)∈Set.Icc (N/F) (F*N))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,let (m,s,h):=z;
      m∈P∧s≤U∧(s:ℝ)∈Set.Icc (R/F) (F*R)∧h.natAbs≤U∧|(h:ℝ)|≤F*(N*Q^2*R^2/x)∧h≠0∧(n:ℤ)≠m∧IsCoprime (m:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
) := by
  classical
  intro hs
  rcases hs with ⟨K,hK,h⟩
  refine ⟨K,hK,?_⟩
  intro x N Q R D e F E hx hF hQ hR hD hDQR hEN hDiag' hReg hExc
    d U hd hdF hdU hU hu hn hr hq P hP T hT wt W hW hw
  have hx₁ : 1≤x := by linarith only [hx]
  have hx₀ : 0<x := by linarith only [hx]
  have hF₁ : 1≤F := by linarith only [hF]
  have hFpos : 0<F := zero_lt_one.trans_le hF₁
  have hQpos : 0<Q := zero_lt_one.trans_le hQ
  have hRpos : 0<R := zero_lt_one.trans_le hR
  have hpow (u:ℝ) (n:ℕ) : (x^u)^n=x^(u*(n:ℝ)) := by
    rw [Real.rpow_mul_natCast hx₀.le]
  have hEF : E=F^7 := by
    change x^(7*e)=(x^e)^7
    rw [hpow]
    congr 1
    push_cast
    ring
  have hE : 1≤E := hEF.symm ▸ one_le_pow₀ hF₁
  have hN : 1≤N := by linarith only [hE,hEN]
  have hNpos : 0<N := zero_lt_one.trans_le hN
  have hF6 : F^6≤E := by
    rw [hEF]
    exact pow_le_pow_right₀ hF₁ (by decide : (6:ℕ)≤7)
  have hAE : 16*F^5≤E := calc
    _ ≤ F*F^5 := mul_le_mul_of_nonneg_right (by linarith only [hF]) (by positivity)
    _ = F^6 := by ring
    _ ≤ _ := hF6
  have hDiag : E^2*Q^2*R≤x := calc
    _ = E^2*(Q^2*R) := by ring
    _ ≤ E^2*x^(1-1/320:ℝ) := mul_le_mul_of_nonneg_left hDiag' (by positivity)
    _ = x^((7*e)*2+(1-1/320:ℝ)) := by
      dsimp only [E]
      rw [hpow,←Real.rpow_add hx₀]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (show (7*e)*2+(1-1/320:ℝ)≤1 by norm_num [e])
  have hF256 : 256≤F^2 := by nlinarith only [hF, sq_nonneg (F-144)]
  have hSaveX : 256*E^6≤x := calc
    _ ≤ F^2*E^6 := mul_le_mul_of_nonneg_right hF256 (by positivity)
    _ = x^(e*2+(7*e)*6) := by
      dsimp only [F,E]
      rw [hpow,hpow,←Real.rpow_add hx₀]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (show e*2+(7*e)*6≤1 by norm_num [e])
  have hSaveQ : E^5*Q^2≤x := calc
    _ ≤ E^5*(Q^2*R) := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (sq_nonneg Q) hR) (by positivity)
    _ ≤ E^5*x^(1-1/320:ℝ) := mul_le_mul_of_nonneg_left hDiag' (by positivity)
    _ = x^((7*e)*5+(1-1/320:ℝ)) := by
      dsimp only [E]
      rw [hpow,←Real.rpow_add hx₀]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (show (7*e)*5+(1-1/320:ℝ)≤1 by norm_num [e])
  let S : Finset ℕ := P.biUnion (fun n => (T n).image (fun z => z.2.1))
  let H : Finset ℤ := P.biUnion (fun n => (T n).image (fun z => z.2.2))
  have hS (a : ℕ) (ha : a∈S) : a≤U ∧ (a:ℝ)∈Set.Icc (R/F) (F*R) := by
    rcases mem_biUnion.mp ha with ⟨n,hn,hh⟩
    rcases mem_image.mp hh with ⟨z,hz,rfl⟩
    exact ⟨(hT n hn z hz).2.1,(hT n hn z hz).2.2.1⟩
  have hH (a : ℤ) (ha : a∈H) : a.natAbs≤U ∧ |(a:ℝ)|≤F*(N*Q^2*R^2/x) := by
    rcases mem_biUnion.mp ha with ⟨n,hn,hh⟩
    rcases mem_image.mp hh with ⟨z,hz,rfl⟩
    exact ⟨(hT n hn z hz).2.2.2.1,(hT n hn z hz).2.2.2.2.1⟩
  refine h x N Q R D hx hF hN hQ hR hD
    (div_le_self hQpos.le hF₁) (le_mul_of_one_le_left hQpos.le hF₁) hDQR
    hF6 hAE hEN hDiag hSaveX hSaveQ hDiag' hReg hExc d U hd hdF hdU hU hu hn hr hq P S H
    (fun n hn => ⟨Nat.cast_pos.1 ((div_pos hNpos hFpos).trans_le (hP n hn).2.1),(hP n hn).1⟩)
    (fun n hn => ⟨Nat.cast_pos.1 ((div_pos hRpos hFpos).trans_le (hS n hn).2.1),(hS n hn).1⟩)
    (fun z hz => (hH z hz).1) (fun n hn => (hP n hn).2)
    (fun n hn => (hS n hn).2) (fun z hz => (hH z hz).2) T ?_ wt W hW hw
  intro n hn z hz
  have h := hT n hn z hz
  exact ⟨h.1,mem_biUnion.mpr ⟨n,hn,mem_image_of_mem _ hz⟩,
    mem_biUnion.mpr ⟨n,hn,mem_image_of_mem _ hz⟩,h.2.2.2.2.2⟩

open Finset Real
open scoped Classical BigOperators ContDiff FourierTransform

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1200000 in
theorem uncappedSmooth_of_projected_support : (
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    2*E≤N→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
    ∀ P:Finset ℕ,
    (∀ n∈P,n≤U∧(n:ℝ)∈Set.Icc (N/F) (F*N))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,let (m,s,h):=z;
      m∈P∧s≤U∧(s:ℝ)∈Set.Icc (R/F) (F*R)∧h.natAbs≤U∧|(h:ℝ)|≤F*(N*Q^2*R^2/x)∧h≠0∧(n:ℤ)≠m∧IsCoprime (m:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
) → (
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    2*E≤N→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d:ℕ,0<d→(d:ℝ)≤F→
    ∀ P:Finset ℕ,
    (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,let (m,s,h):=z;
      m∈P∧(s:ℝ)∈Set.Icc (R/F) (F*R)∧|(h:ℝ)|≤F*(N*Q^2*R^2/x)∧h≠0∧(n:ℤ)≠m∧IsCoprime (m:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
) := by
  intro hS
  rcases hS with ⟨K,hK,h⟩
  refine ⟨K,hK,?_⟩
  intro x N Q R D e F E hx hF hQ hR hD hDQR hEN hDiag hReg hExc d hd hdF P hP T hT wt W hW hw
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hE₁ : 1 ≤ E := by
    dsimp only [E]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx₁
      (show (0:ℝ) ≤ 7*e by norm_num [e])
  have hN : 1 ≤ N := by linarith only [hE₁,hEN]
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hF₀ : 0 ≤ F := by positivity
  have hLoss : x^(1-1/320:ℝ) ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
      (show (1-1/320:ℝ) ≤ 1 by norm_num)
  have hDx := hDiag.trans hLoss
  have hRx := hReg.trans hLoss
  have hFx : F ≤ x := by
    dsimp only [F]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
      (show e ≤ 1 by norm_num [e])
  have hNx : N ≤ x := calc
    _ = N^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ N^(5/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ ≤ N^(5/2:ℝ)*Q := le_mul_of_one_le_right (by positivity) hQ
    _ ≤ N^(5/2:ℝ)*Q*R^(5/2:ℝ) := le_mul_of_one_le_right (by positivity)
      (by simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hR (show (0:ℝ) ≤ 5/2 by norm_num))
    _ ≤ _ := hRx
  have hQx : Q ≤ x := calc
    _ ≤ Q*Q := le_mul_of_one_le_right hQ₀ hQ
    _ = Q^2 := (pow_two Q).symm
    _ ≤ Q^2*R := le_mul_of_one_le_right (by positivity) hR
    _ ≤ _ := hDx
  have hRx' : R ≤ x := calc
    _ ≤ Q^2*R := le_mul_of_one_le_left hR₀ (one_le_pow₀ hQ)
    _ ≤ _ := hDx
  let U := ⌊x^3⌋₊
  have hxU : x ≤ (U:ℝ) := by
    refine (Nat.le_ceil x).trans ?_
    have hx₂ : 0 ≤ x - 2 := by linarith only [hx]
    have h₁ : x + 1 ≤ x^2 := by
      nlinarith only [hx, mul_nonneg hx₀.le hx₂]
    have h₂ : x^2 ≤ x^3 := by
      nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₁)]
    exact_mod_cast (show ⌈x⌉₊ ≤ U from Nat.le_floor
      ((Nat.ceil_lt_add_one hx₀.le).le.trans (h₁.trans h₂)))
  have hU : 1 ≤ U := by
    exact_mod_cast (hx₁.trans hxU)
  have hUc : (U:ℝ) ≤ x^3 := Nat.floor_le (by positivity)
  have hdU : d ≤ U := by
    exact_mod_cast (hdF.trans (hFx.trans hxU))
  have hxx : x*x ≤ x^3 := by
    nlinarith only [hx, sq_nonneg (x-1), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₁)]
  have hfx (L : ℝ) (hL : 0≤L) (hLx : L≤x) : F*L ≤ x^3 :=
    (mul_le_mul hFx hLx hL hx₀.le).trans hxx
  have hHx : F*(N*Q^2*R^2/x) ≤ x^3 := calc
    _ = F*N*R*((Q^2*R)/x) := by field_simp [hx₀.ne'] <;> ring
    _ ≤ F*N*R := mul_le_of_le_one_right (by positivity) ((div_le_one hx₀).2 hDx)
    _ ≤ x*x*x := by gcongr
    _ = x^3 := by ring
  refine h x N Q R D hx hF hQ hR hD hDQR hEN hDiag hReg hExc d U hd hdF hdU
    hU hUc (hNx.trans hxU) (hRx'.trans hxU) (hQx.trans hxU) P
    (fun n hn => ⟨Nat.le_floor ((hP n hn).2.trans (hfx N hN₀ hNx)),hP n hn⟩) T ?_ wt W hW hw
  intro n hn z hz
  have h0 := hT n hn z hz
  have habs : (z.2.2.natAbs:ℝ) = |(z.2.2:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hnat : z.2.2.natAbs ≤ U := Nat.le_floor (habs.trans_le (h0.2.2.1.trans hHx))
  exact ⟨h0.1,Nat.le_floor (h0.2.1.2.trans (hfx R hR₀ hRx')),h0.2.1,hnat,h0.2.2⟩

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1200000 in
theorem projected_support_of_uncappedSmooth : (
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    2*E≤N→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d:ℕ,0<d→(d:ℝ)≤F→
    ∀ P:Finset ℕ,
    (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,let (m,s,h):=z;
      m∈P∧(s:ℝ)∈Set.Icc (R/F) (F*R)∧|(h:ℝ)|≤F*(N*Q^2*R^2/x)∧h≠0∧(n:ℤ)≠m∧IsCoprime (m:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
) → (
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    2*E≤N→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
    ∀ P:Finset ℕ,
    (∀ n∈P,n≤U∧(n:ℝ)∈Set.Icc (N/F) (F*N))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,let (m,s,h):=z;
      m∈P∧s≤U∧(s:ℝ)∈Set.Icc (R/F) (F*R)∧h.natAbs≤U∧|(h:ℝ)|≤F*(N*Q^2*R^2/x)∧h≠0∧(n:ℤ)≠m∧IsCoprime (m:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
) := by
  intro hQ
  rcases hQ with ⟨K,hK,h⟩
  refine ⟨K,hK,?_⟩
  intro x N Q R D e F E hx hF hQ hR hD hDQR hEN hDiag hReg hExc d U hd hdF hdU hU
    hu hn hr hq P hP T hT wt W hW hw
  refine h x N Q R D hx hF hQ hR hD hDQR hEN hDiag hReg hExc d hd hdF P
    (fun n hn => (hP n hn).2) T ?_ wt W hW hw
  intro n hn z hz
  have h := hT n hn z hz
  exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩

open Filter Finset Real MeasureTheory
open scoped Classical BigOperators ContDiff FourierTransform SchwartzMap Interval

open Filter Finset Real MeasureTheory
open scoped Classical BigOperators Topology ContDiff FourierTransform SchwartzMap Interval

private theorem local_taylor_scale {P L Y Z:ℝ} (hP:1≤P) (hPL:P≤L) (hZ:1≤Z)
    (hScale:Y*Y≤(P*(L/P)^(31/16:ℝ))*Z) :
    max 1 (Y^2*P/L^2)≤Z := by
  have hP₀ := zero_lt_one.trans_le hP
  have hL₀ := hP₀.trans_le hPL
  have hExp : (L/P)^(31/16:ℝ)≤(L/P)^(2:ℝ) :=
    rpow_le_rpow_of_exponent_le ((one_le_div hP₀).mpr hPL) (by norm_num)
  have h₂ := hScale.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp hP₀.le) ((zero_le_one : (0:ℝ)≤1).trans hZ))
  have he : Y*Y/(P*(L/P)^(2:ℝ))=Y^2*P/L^2 := by
    rw [rpow_two]
    field_simp <;> ring
  rw [← he]
  refine max_le hZ ((div_le_iff₀ (show 0<P*(L/P)^(2:ℝ) by positivity)).mpr ?_)
  simpa only [mul_comm Z] using h₂

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem rectangle_from_local_taylor_transport : (
  let Qs:=Finset (ℕ×ℕ)
   let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
   ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
   (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
   let boxes(P N L μ:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ):=
   1≤P∧P≤L∧1≤N∧N≤L∧P≤(A:ℝ)∧(I:ℝ)≤2*P∧
   (∀ i∈range I,(A:ℝ)+i≤2*P)∧
   (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))∧
   (∀ q:Q,let (u,s):=q.val
   1<u∧u.Coprime s∧↑(u*s)∈Set.Icc L (2*L)∧((u*s).divisors.card:ℝ)≤μ)
   let z(P L Y:ℝ):ℝ:=max 1 (Y^2*P/L^2)
   let p(e P N L μ Y r A:ℝ):ℝ:=
   (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*z P L Y/L))*(1+sqrt (N/L))))*sqrt A
   let m(Q:Qs)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2
   let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
   ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
   let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
   w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
   let r:=z^2+(w*x/N)^2
   (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
   Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
   let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
   let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊
   ∀ e>(0:ℝ),
   ∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
   boxes P N L μ Q A B I J→1≤Y→∀ K≥H P N Y,∀ (d:Q→ℕ→ℂ)(t s:ℝ),
   t∈Set.Icc 0 64→s∈Set.Icc 0 64→
   (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
   g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤
   V*p e P N L μ Y Q.card (m Q J d)
) → (
  let Ω:=Finset (ℕ×ℕ);
  let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
   ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
   (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0;
  let m(Q:Ω)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2;
  let p(e P N L μ Y Z r A:ℝ):ℝ:=
   (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*Z/L))*(1+sqrt (N/L))))*sqrt A;
  let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
   ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
   let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
   w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
   let r:=z^2+(w*x/N)^2
   (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
   Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)));
  let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120;
  let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let f(C D:ℝ)(u s K:ℕ)(j l:ℤ):ℂ:=
   ∑ r∈Icc 1 (K/s),(v ((r:ℝ)/C):ℂ)*(let c:=r*s;
   if u.Coprime c then if hc:0<c then
     (letI:NeZero c:=⟨hc.ne'⟩;
     ((D/(c:ℝ)) • (𝓕 (fun y:ℝ=>(v y:ℂ))) (D/(c:ℝ)*j))*
     k c j (l*u.gcdA c))
   else 0 else 0);
  let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊;
  ∀ e>(0:ℝ),∃ W≥0,∀ P N L S U C D μ:ℝ,
  1≤P→P≤L→1≤N→N≤L→0<S→0≤U→0<C→0≤D→0≤μ→
  ∀ T:Ω, (∀ q:T,let (u,s):=q.val;1<u∧0<s∧u.Coprime s∧
   ((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤U∧(s:ℝ)∈Set.Icc S (2*S)∧((u*s).divisors.card:ℝ)≤μ)→
  ∀ (A B:ℤ)(I J:ℕ),P≤(A:ℝ)→(I:ℝ)≤2*P→(J:ℝ)≤2*N→
  (∀ i∈range I,((A+(i:ℤ)):ℝ)≤2*P)→
  (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))→
  ∀ K:ℕ,
  let X:=sqrt (P*N/L)/(C*sqrt S);let Y:=X⁻¹;
  let Z:=max 1 (Y*Y/(P*(L/P)^(31/16:ℝ)));
  X≤1/16→H P N Y≤K→
  (∀ q:T,∀ i∈range I,∀ j∈range J,∀ c∈Icc 1 K,
   q.1.2∣c→q.1.1.Coprime c→
   sqrt (((B+(j:ℤ)).natAbs:ℝ)*(A+(i:ℤ)).natAbs)/(c*sqrt q.1.1)≤1)→
  ∀ V≥0,
  (∀ y∈Set.Icc 1 Y,H P N y≤K→∀ i≤I,∀ j≤J,∀ (d:T→ℕ→ℂ)(t s:ℝ),t∈Set.Icc 0 64→s∈Set.Icc 0 64→
   (∑ q∈T.attach,‖∑ a∈range i,∑ b∈range j,d q b*g q.1.1 q.1.2 K (A+a) (B+b) (fun u v=>h (y*u) t*h (y*v) s/y)‖)≤
   V*p e P N L μ y Z T.card (m T j d))→
  ∀ d:T→ℕ→ℂ,
  ‖∑ q∈T.attach,∑ i∈range I,∑ j∈range J,d q j*f C D q.1.1 q.1.2 K (A+i) (B+j)‖≤
   W*(1+V)*p e P N L μ Y Z T.card (m T J d)*(D*sqrt U)
) → (
  let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let f(C D:ℝ)(u s K:ℕ)(j l:ℤ):ℂ:=
   ∑ r∈Icc 1 (K/s),(v ((r:ℝ)/C):ℂ)*(let c:=r*s;
   if u.Coprime c then if hc:0<c then
     (letI:NeZero c:=⟨hc.ne'⟩;
     ((D/(c:ℝ)) • (𝓕 (fun y:ℝ=>(v y:ℂ))) (D/(c:ℝ)*j))*
     ∑ z:ZMod c,ZMod.stdAddChar ((j:ZMod c)*z)*
       (if IsUnit z then ZMod.stdAddChar (((l*u.gcdA c:ℤ):ZMod c)*z⁻¹) else 0))
   else 0 else 0);
  ∀ b:Bool,∀ e>(0:ℝ),∃ V≥(0:ℝ),∀ P N L S U C D μ:ℝ,
  1≤P→P≤L→1≤N→N≤L→0<S→0≤U→0<C→0≤D→0≤μ→
  ∀ T:Finset (ℕ×ℕ), (∀ q:T,let u:=q.1.1;let s:=q.1.2;1<u∧0<s∧u.Coprime s∧
   ((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤U∧(s:ℝ)∈Set.Icc S (2*S)∧((u*s).divisors.card:ℝ)≤μ)→
  ∀ (A B:ℤ)(I J:ℕ),P≤(A:ℝ)→(I:ℝ)≤2*P→(J:ℝ)≤2*N→
  (∀ i∈range I,((A+(i:ℤ)):ℝ)≤2*P)→
  (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))→
  (∀ j∈range J,if b then 0<B+(j:ℤ) else B+(j:ℤ)<0)→
  ∀ (d:T→ℕ→ℂ)(K:ℕ),
  let X:=sqrt (P*N/L)/(C*sqrt S);let Y:=X⁻¹;let a:=(1/4096)/(2*(P+N)*Y);
  let Z:=max 1 (Y*Y/(P*(L/P)^(31/16:ℝ)));
  X≤1/16→⌊sqrt ((64/Y)/a)/a⌋₊≤K→
  (∀ q:T,∀ i∈range I,∀ j∈range J,∀ c∈Icc 1 K,
   q.1.2∣c→q.1.1.Coprime c→
   sqrt (((B+(j:ℤ)).natAbs:ℝ)*(A+(i:ℤ)).natAbs)/(c*sqrt q.1.1)≤1)→
  ‖∑ q∈T.attach,∑ i∈range I,∑ j∈range J,d q j*f C D q.1.1 q.1.2 K (A+i) (B+j)‖≤
   V*(1+log Y)^2*(sqrt ((T.card:ℝ)*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*Z/L))*(1+sqrt (N/L))))*
   (D*sqrt U)*sqrt (∑ q∈T.attach,∑ j∈range J,‖d q j‖^2)
) := by
  intro hRaw hLocal v f b e he
  obtain ⟨V,hV,hV'⟩ := hRaw e he
  obtain ⟨W,hW,hW'⟩ := hLocal e he
  refine ⟨W*(1+V),by positivity,?_⟩
  intro P N L S U C D μ hP hPL hN hNL hS hU hC hD hμ T hT
    A B I J hA hI hJ hAu hBu hs d K X Y a Z hX hK hG
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hL₀ : 0 < L := hP₀.trans_le hPL
  have hX₀ : 0 < X := div_pos (sqrt_pos.2 (div_pos (mul_pos hP₀ hN₀) hL₀))
    (mul_pos hC (sqrt_pos.2 hS))
  have hY : 1≤Y := (one_le_inv₀ hX₀).2 (hX.trans (by norm_num))
  have hZ : 1≤Z := le_max_left _ _
  have hPL₀ : 0 < P*(L/P)^(31/16:ℝ) :=
    mul_pos hP₀ (rpow_pos_of_pos (div_pos hL₀ hP₀) _)
  have hScale : Y*Y≤(P*(L/P)^(31/16:ℝ))*Z := calc
    _ = (P*(L/P)^(31/16:ℝ))*(Y*Y/(P*(L/P)^(31/16:ℝ))) := by field_simp [hPL₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hPL₀.le
  have h := hW' P N L S U C D μ hP hPL hN hNL hS hU hC hD hμ T hT
    A B I J hA hI hJ hAu hBu K hX hK hG V hV (by
      intro y hy hKy i hi j hj d' t s ht ht'
      have hy' : 0≤y := zero_le_one.trans hy.1
      have hScale' := (mul_le_mul hy.2 hy.2 hy' (zero_lt_one.trans_le hY).le).trans hScale
      have hLess := local_taylor_scale hP hPL hZ hScale'
      have hRaw := hV' P N L μ y T A B i j
        ⟨hP,hPL,hN,hNL,hA,(Nat.cast_le.mpr hi).trans hI,
          fun k hk => by simpa only [Int.cast_add,Int.cast_natCast] using hAu k (range_mono hi hk),
          fun k hk => hBu k (range_mono hj hk),
          fun q => ⟨(hT q).1,(hT q).2.2.1,(hT q).2.2.2.1,(hT q).2.2.2.2.2.2⟩⟩
        hy.1 K hKy d' t s ht ht'
      refine hRaw.trans ?_
      have hRoot := sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLess hN₀.le) hL₀.le)
      have hWeight : 0 ≤ μ*(L*P)*(L*P)^e := by positivity
      have hTail := sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hRoot) hWeight)
        (show 0 ≤ 1+sqrt (N/L) by positivity))
      have hBracket := add_le_add (le_refl (sqrt ((T.card : ℝ)*P))) hTail
      have hCoef := mul_le_mul_of_nonneg_left hBracket (show 0 ≤ V*(1+log y)^2 by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCoef
        (sqrt_nonneg (∑ q∈T.attach,∑ j'∈range j,‖d' q j'‖^2))) d
  convert h using 1
  · dsimp only [f, v]
    congr 1
    refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    apply congrArg (fun z : ℂ => d q j * z)
    refine sum_congr rfl fun r _ => ?_
    by_cases hc : q.val.1.Coprime (r*q.val.2)
    · by_cases hp : 0 < r*q.val.2
      · simp only [if_pos hc, dif_pos hp]
      · simp only [if_pos hc, dif_neg hp, mul_zero]
    · simp only [if_neg hc, mul_zero]
  · ring

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

open Real renaming sqrt → ϱ
open Finset renaming range → ι
open Set renaming Icc → 𝒥
open ZMod renaming stdAddChar → χ

def H1 : Prop :=
  let Ω:=Finset (ℕ×ℕ);let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;∑z:ZMod q,χ ((m:ZMod q)*z)*(if IsUnit z then χ ((n:ZMod q)*z⁻¹) else 0)) else 0;let m(Q:Ω)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑q∈Q.attach,∑j∈ι J,‖d q j‖^2;let p(e P N L μ Y Z r A:ℝ):ℝ:=(1+log Y)^2*(ϱ (r*P)+ϱ (μ*(L*P)*(L*P)^e*(1+ϱ (N*Z/L))*(1+ϱ (N/L))))*ϱ A;let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=∑c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),let w:ℝ:=c*ϱ u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs;w⁻¹•(k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,let r:=z^2+(w*x/N)^2;(N/(x^2*ϱ (N*M)))•((F x (M*x/N/r):ℂ)*Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)));let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120;let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;let f(C D:ℝ)(u s K:ℕ)(j l:ℤ):ℂ:=∑r∈Icc 1 (K/s),(v ((r:ℝ)/C):ℂ)*(let c:=r*s;if u.Coprime c then if hc:0<c then (letI:NeZero c:=⟨hc.ne'⟩;((D/(c:ℝ))•(𝓕 (fun y:ℝ=>(v y:ℂ))) (D/(c:ℝ)*j))*k c j (l*u.gcdA c)) else 0 else 0);let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊ϱ ((64/Y)/l)/l⌋₊;∀e>(0:ℝ),∃W≥0,∀P N L S U C D μ:ℝ,1≤P→P≤L→1≤N→N≤L→0<S→0≤U→0<C→0≤D→0≤μ→∀T:Ω,(∀q:T,let (u,s):=q.val;1<u∧0<s∧u.Coprime s∧((u*s:ℕ):ℝ)∈𝒥 L (2*L)∧(u:ℝ)≤U∧(s:ℝ)∈𝒥 S (2*S)∧((u*s).divisors.card:ℝ)≤μ)→∀(A B:ℤ)(I J:ℕ),P≤(A:ℝ)→(I:ℝ)≤2*P→(J:ℝ)≤2*N→(∀i∈ι I,((A+(i:ℤ)):ℝ)≤2*P)→(∀j∈ι J,((B+(j:ℤ)).natAbs:ℝ)∈𝒥 N (2*N))→∀K:ℕ,let X:=ϱ (P*N/L)/(C*ϱ S);let Y:=X⁻¹;let Z:=max 1 (Y*Y/(P*(L/P)^(31/16:ℝ)));X≤1/16→H P N Y≤K→(∀q:T,∀i∈ι I,∀j∈ι J,∀c∈Icc 1 K,q.1.2∣c→q.1.1.Coprime c→ϱ (((B+(j:ℤ)).natAbs:ℝ)*(A+(i:ℤ)).natAbs)/(c*ϱ q.1.1)≤1)→∀V≥0,(∀y∈𝒥 1 Y,H P N y≤K→∀i≤I,∀j≤J,∀(d:T→ℕ→ℂ)(t s:ℝ),t∈𝒥 0 64→s∈𝒥 0 64→(∑q∈T.attach,‖∑a∈ι i,∑b∈ι j,d q b*g q.1.1 q.1.2 K (A+a) (B+b) (fun u v=>h (y*u) t*h (y*v) s/y)‖)≤V*p e P N L μ y Z T.card (m T j d))→∀d:T→ℕ→ℂ,‖∑q∈T.attach,∑i∈ι I,∑j∈ι J,d q j*f C D q.1.1 q.1.2 K (A+i) (B+j)‖≤W*(1+V)*p e P N L μ Y Z T.card (m T J d)*(D*ϱ U)

def H2 : Prop :=
  (let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;let f(C D:ℝ)(u s K:ℕ)(j l:ℤ):ℂ:=∑r∈Icc 1 (K/s),(v ((r:ℝ)/C):ℂ)*(let c:=r*s;if u.Coprime c then if hc:0<c then (letI:NeZero c:=⟨hc.ne'⟩;((D/(c:ℝ))•(𝓕 (fun y:ℝ=>(v y:ℂ))) (D/(c:ℝ)*j))*∑z:ZMod c,χ ((j:ZMod c)*z)*(if IsUnit z then χ (((l*u.gcdA c:ℤ):ZMod c)*z⁻¹) else 0)) else 0 else 0);∀b:Bool,∀e>(0:ℝ),∃V≥(0:ℝ),∀P N L S U C D μ:ℝ,1≤P→P≤L→1≤N→N≤L→0<S→0≤U→0<C→0≤D→0≤μ→∀T:Finset (ℕ×ℕ),(∀q:T,let u:=q.1.1;let s:=q.1.2;1<u∧0<s∧u.Coprime s∧((u*s:ℕ):ℝ)∈𝒥 L (2*L)∧(u:ℝ)≤U∧(s:ℝ)∈𝒥 S (2*S)∧((u*s).divisors.card:ℝ)≤μ)→∀(A B:ℤ)(I J:ℕ),P≤(A:ℝ)→(I:ℝ)≤2*P→(J:ℝ)≤2*N→(∀i∈ι I,((A+(i:ℤ)):ℝ)≤2*P)→(∀j∈ι J,((B+(j:ℤ)).natAbs:ℝ)∈𝒥 N (2*N))→(∀j∈ι J,if b then 0<B+(j:ℤ) else B+(j:ℤ)<0)→∀(d:T→ℕ→ℂ)(K:ℕ),let X:=ϱ (P*N/L)/(C*ϱ S);let Y:=X⁻¹;let a:=(1/4096)/(2*(P+N)*Y);let Z:=max 1 (Y*Y/(P*(L/P)^(31/16:ℝ)));X≤1/16→⌊ϱ ((64/Y)/a)/a⌋₊≤K→(∀q:T,∀i∈ι I,∀j∈ι J,∀c∈Icc 1 K,q.1.2∣c→q.1.1.Coprime c→ϱ (((B+(j:ℤ)).natAbs:ℝ)*(A+(i:ℤ)).natAbs)/(c*ϱ q.1.1)≤1)→‖∑q∈T.attach,∑i∈ι I,∑j∈ι J,d q j*f C D q.1.1 q.1.2 K (A+i) (B+j)‖≤V*(1+log Y)^2*(ϱ ((T.card:ℝ)*P)+ϱ (μ*(L*P)*(L*P)^e*(1+ϱ (N*Z/L))*(1+ϱ (N/L))))*(D*ϱ U)*ϱ (∑q∈T.attach,∑j∈ι J,‖d q j‖^2))→(let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩:ContDiffBump (3/2:ℝ));∃K>(0:ℝ),∀x N Q R D:ℝ,let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);9≤x→144≤F→1≤Q→1≤R→1≤D→D∈𝒥 (Q*R/F) (F*(Q*R))→2*E≤N→Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→∀d:ℕ,0<d→(d:ℝ)≤F→∀P:Finset ℕ,(∀n∈P,(n:ℝ)∈𝒥 (N/F) (F*N))→∀T:ℕ→Finset (ℕ×ℕ×ℤ),(∀n∈P,∀z∈T n,let (m,s,h):=z;m∈P∧(s:ℝ)∈𝒥 (R/F) (F*R)∧|(h:ℝ)|≤F*(N*Q^2*R^2/x)∧h≠0∧(n:ℤ)≠m∧IsCoprime (m:ℤ) n)→∀(w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀n∈P,∀z∈T n,‖w n z‖≤W)→(∑r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑n∈P,‖∑z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;if u.Coprime v then w n z*fourier 1 (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle) else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro transport hCarry hTaylor
  have hRect := rectangle_from_local_taylor_transport
    (InversePhase.taylor_of_uniform hTaylor) transport
  exact exactSmooth_of_projected_support (projected_support_of_uncappedSmooth (hCarry hRect))

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
