import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1

/-!
改编自 OpenAI/math 的 JointDickman。对任意固定模数，先控制扭转的短区间均方，
再将其用于算术模型均值。
-/
open Filter Topology Finset Real
open ArithmeticFunction (cardFactors)
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1
theorem twist : ∃ f : (J : ℕ) → (Fin (J-1) → ℂ) → ℂ → Finset ℕ → (ℕ → ℝ) →
    (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ → ℝ → ℂ,
    f = fun (J : ℕ) (z : Fin (J-1) → ℂ) (u : ℂ) (P : Finset ℕ) (t : ℕ → ℝ) (q : ℕ)
      (χ : DirichletCharacter ℂ q) (x H y : ℝ) =>
      let w := fun n : ℕ => if n = 0 then 0 else ∏ p ∈ P, if p ∣ n then t p else 1
      (∑ n ∈ Ioc ⌊y⌋₊ ⌊y+H⌋₊, (bin.choose J z x n-u)*(w n : ℂ)*χ (n : ZMod q))/(H : ℂ) :=
  ⟨_, rfl⟩

def H1 : Prop :=
  ((Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) ∧
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) ∧
  (∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1 → ∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t|≤X →
    R≤∑ p∈(Icc 2 ⌊X⌋₊).filter Nat.Prime,
     (1-((if p=0 then 0 else χ (p:ZMod q))*Complex.exp (-((t*log p:ℝ):ℂ)*Complex.I)).re)/(p:ℝ)) ∧
  (∀ B:ℝ,1/2≤B → ∃ A δ:ℝ,0<A ∧ 0<δ ∧ ∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),
  U^(1/2:ℝ)≤|Z| → |Z|≤U^B → U≤(L:ℝ) → (R:ℝ)≤2*U →
  ‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))) →
  (∀ J:ℕ,0<J→∀ z:Fin (J-1)→ℂ,(∀ i,‖z i‖≤1)→∀ u:ℂ,‖u‖≤1→
  (∀ d:ℝ,0<d→Tendsto (center.choose J z u d) atTop (𝓝 0))→
  ∀ P:ℕ→Finset ℕ,(∀ B p,p∈P B→p.Prime)→∀ t:ℕ→ℕ→ℝ,(∀ B p,p∈P B→0≤t B p∧t B p≤1)→
  ∀ q:ℕ,∀ [NeZero q],∀ A x H:ℕ→ℝ,(∀ B,0<A B)→Tendsto x atTop atTop→Tendsto H atTop atTop→
  ∀ e:ℝ,0<e→∀ᶠ B in atTop,∀ᶠ n in atTop,∀ χ:DirichletCharacter ℂ q,
  (1/(A B*x n))*(∫ y in (A B*x n)..2*(A B*x n),
  ‖twist.choose J z u (P B) (t B) q χ (x n) (H B) y‖^2)<e)

def H2 : Prop :=
  (∀ z:ℝ,z=1/4∨z=1/2→∃ c:ℕ→ℝ,c 0=(∏' p:{p:ℕ // p.Prime},(1+z/(p.val:ℝ))*(1-1/(p.val:ℝ))^z)/Real.Gamma z∧0<c 0∧∀ H:ℕ,∃ C:ℝ,0≤C∧∀ Y:ℝ,3≤Y→|(∑ n∈Ioc 0 ⌊Y⌋₊,if Squarefree n then z^cardFactors n else 0)- Y*∑ j∈range (H+1),c j*(log Y)^(z-1-j)|≤C*Y*(log Y)^(z-2-H)) →
  (∀ z:ℝ,z=1/4∨z=1/2→∀ C D:ℝ,0<C→0≤D→∃ K:ℝ,0≤K∧∀ Y:ℝ,3≤Y→∀ q:ℕ,∀ [NeZero q],(q:ℝ)≤(log Y)^C→∀ χ:DirichletCharacter ℂ q,χ≠1→‖∑ n∈Ioc 0 ⌊Y⌋₊,((if Squarefree n then z^cardFactors n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤K*Y*(log Y)^(-D)) →
  (Tendsto (fun x:ℝ=> log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ))) atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ J:ℕ,0<J→∀ z:Fin (J-1)→ℂ,(∀ i,‖z i‖≤1)→∀ u:ℂ,‖u‖≤1→(∀ d:ℝ,0<d→Tendsto (center.choose J z u d) atTop (𝓝 0))→∀ P:ℕ→Finset ℕ,(∀ B p,p∈P B→p.Prime)→∀ t:ℕ→ℕ→ℝ,(∀ B p,p∈P B→0≤t B p∧t B p≤1)→∀ q:ℕ,∀ [NeZero q],∀ A x H:ℕ→ℝ,(∀ B,0<A B)→Tendsto x atTop atTop→Tendsto H atTop atTop→∀ e:ℝ,0<e→∀ᶠ B in atTop,∀ᶠ n in atTop,∀ χ:DirichletCharacter ℂ q,(1/(A B*x n))*(∫ y in (A B*x n)..2*(A B*x n),‖twist.choose J z u (P B) (t B) q χ (x n) (H B) y‖^2)<e) →
  (let D:=Fin 4 →₀ ℕ
  ∀J:ℕ,0<J→∀z:Fin (J-1)→ℂ,(∀i,‖z i‖=1)→∀v:ℂ,‖v‖≤1→(∀a:ℝ,0<a→Tendsto (center.choose J z v a) atTop (𝓝 0))→∀P:MvPolynomial (Fin 4) ℝ,∀m:D→ℕ,(∀d,0< m d)→∀c:D→ℕ→ℝ,(∀d,c d 0=leading.choose)→∀s:D→ℕ,∀h k:ℝ,0<h→0<k→∀x:ℕ→ℝ,∀T H R M:ℕ→ℕ,∀L:ℕ,∀t C:ℝ,Tendsto x atTop atTop→Tendsto R atTop atTop→Tendsto (fun i↦(R i:ℝ)/T i) atTop (𝓝 0)→(∀ᶠ i in atTop,0<T i∧log (T i)≤(i:ℝ)/10∧h*T i≤H i)→(∀ᶠ i in atTop,0<M i)→∀e:ℝ,0<e→∀ᶠ i in atTop,∀ᶠ n in atTop,∀f:ℕ→ℝ,(∀u,|f u|≤3)→
  (∑u∈range ⌊k*T i*x n⌋₊,|(energy.choose J z v (x n) (M i) u (arithmeticModel.choose series.choose P m i L (T i) (H i) (M i) u t C c s (f u))).re|/(M i:ℝ))/(T i*x n)<e)

theorem main : H1 → H2 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro hshort hmean hsd hsw h
  exact hmean hsd hsw h.1 h.2.1 (hshort h)

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1
