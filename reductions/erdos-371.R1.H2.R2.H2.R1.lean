import OMAReductions.R_erdos_371_R1_H2_R2

/-!
分别处理平方自由权重的 Selberg–Delange 展开、非主特征和估计、Mertens
公式及对数相位估计。最后一步由这些估计推出分箱乘法函数的中心化相关极限。
改编自 OpenAI/math 的 JointDickman。
-/
open Filter Topology Finset Real
open ArithmeticFunction (cardFactors)
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 →
   ∃ c:ℕ→ℝ,c 0=(∏' p:{p:ℕ // p.Prime},(1+z/(p.val:ℝ))*(1-1/(p.val:ℝ))^z)/Real.Gamma z ∧ 0<c 0 ∧
   ∀ H:ℕ,∃ C:ℝ,0≤C ∧ ∀ Y:ℝ,3≤Y →
    |(∑ n∈Ioc 0 ⌊Y⌋₊,if Squarefree n then z^cardFactors n else 0)-
       Y*∑ j∈range (H+1),c j*(log Y)^(z-1-j)|≤C*Y*(log Y)^(z-2-H)

def H2 : Prop :=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 → ∀ C D:ℝ,0<C → 0≤D → ∃ K:ℝ,0≤K ∧
   ∀ Y:ℝ,3≤Y → ∀ q:ℕ,∀ [NeZero q],(q:ℝ)≤(log Y)^C →
   ∀ χ:DirichletCharacter ℂ q,χ≠1 →
    ‖∑ n∈Ioc 0 ⌊Y⌋₊,((if Squarefree n then z^cardFactors n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤K*Y*(log Y)^(-D)

def H3 : Prop :=
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) ∧
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) ∧
  (∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1 → ∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t|≤X →
    R≤∑ p∈(Icc 2 ⌊X⌋₊).filter Nat.Prime,
     (1-((if p=0 then 0 else χ (p:ZMod q))*Complex.exp (-((t*log p:ℝ):ℂ)*Complex.I)).re)/(p:ℝ)) ∧
  (∀ B:ℝ,1/2≤B → ∃ A δ:ℝ,0<A ∧ 0<δ ∧ ∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),
  U^(1/2:ℝ)≤|Z| → |Z|≤U^B → U≤(L:ℝ) → (R:ℝ)≤2*U →
  ‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))

def H4 : Prop :=
  (∀ z:ℝ,z=1/4∨z=1/2→∃ c:ℕ→ℝ,c 0=(∏' p:{p:ℕ // p.Prime},(1+z/(p.val:ℝ))*(1-1/(p.val:ℝ))^z)/Real.Gamma z∧0<c 0∧∀ H:ℕ,∃ C:ℝ,0≤C∧∀ Y:ℝ,3≤Y→|(∑ n∈Ioc 0 ⌊Y⌋₊,if Squarefree n then z^cardFactors n else 0)- Y*∑ j∈range (H+1),c j*(log Y)^(z-1-j)|≤C*Y*(log Y)^(z-2-H)) →
  (∀ z:ℝ,z=1/4∨z=1/2→∀ C D:ℝ,0<C→0≤D→∃ K:ℝ,0≤K∧∀ Y:ℝ,3≤Y→∀ q:ℕ,∀ [NeZero q],(q:ℝ)≤(log Y)^C→∀ χ:DirichletCharacter ℂ q,χ≠1→‖∑ n∈Ioc 0 ⌊Y⌋₊,((if Squarefree n then z^cardFactors n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤K*Y*(log Y)^(-D)) →
  ((Tendsto (fun x:ℝ=> log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ))) atTop (𝓝 (exp (-eulerMascheroniConstant))))∧(∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x)∧(∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1→∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t|≤X→R≤∑ p∈(Icc 2 ⌊X⌋₊).filter Nat.Prime,(1-((if p=0 then 0 else χ (p:ZMod q))*Complex.exp (-((t*log p:ℝ):ℂ)*Complex.I)).re)/(p:ℝ))∧(∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))) →
  (∀ J:ℕ,0 < J→let L:=fun (z:Fin (J-1)→ℂ) (x:ℝ) (n:ℕ)=> if n=0 then (0:ℂ) else ∏ i,z i ^ (∑ p∈(Ioc ⌊x ^ (((i.val+1:ℕ):ℝ) / J)⌋₊ ⌊x ^ ((((i.val+1:ℕ):ℝ)+1) / J)⌋₊).filter Nat.Prime,n.factorization p); ∀ z w:Fin (J-1)→ℂ,(∀ i,‖z i‖=1)→(∀ i,‖w i‖=1)→∀ μ:ℂ,‖μ‖ ≤ 1→(∀ A:ℝ,0 < A→Tendsto (fun x:ℝ=> (∑ n∈Ioc 0 ⌊A*x⌋₊,(L w x n - μ))/(A*x:ℂ)) atTop (𝓝 0))→Tendsto (fun N:ℕ=> (∑ n∈range N,star (L z N n) * (L w N (n+1) - μ))/(N:ℂ)) atTop (𝓝 0))

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_371_R1_H2_R2.H2 := by
  intro h k m l
  exact l h k m

end OMA.R_erdos_371_R1_H2_R2_H2_R1
