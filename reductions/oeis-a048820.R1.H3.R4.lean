import OMAReductions.R_oeis_a048820_R1

/-! Two distinct crossings split into two separately persistent children. The determinant and the dyadic scale impose a necessary integer approximation at their splitting cell. It suffices to certify extinction of one child at each cell meeting this approximation. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R4
open Set OMA.S_oeis_a048820

def H1 : Prop :=
  let tick : List (ℤ × ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ × ℤ) := fun xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  let walk := fun (xs : List (ℤ × ℤ × ℤ × ℤ)) (j : ℕ) => Nat.rec xs (fun _ acc => tick acc) j
  ∃ base : ℕ,(walk [(12,7,-4,-5)] base).length=1 ∧ ∀ n ≥ base, ∀ t u d e : ℤ, (t,u,d,e) ∈ walk [(12,7,-4,-5)] n →
    (let s:=t+u
    let g:=2*d+t+(2*e+u)
    let a:=if 0<g then u else t
    ∀ h : ℕ,(2:ℤ)^h*(2^n*64) ≤ a*s → (a+h*s)*|g| < 2^n*64) → ∃ j : ℕ, walk [(t,t+u,2*d,2*(d+e))] j=[] ∨ walk [(t+u,u,2*(d+e)+t+u,2*e+u)] j=[]

def H2 : Prop :=
  let tick : List (ℤ × ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ × ℤ) := fun xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  let walk := fun (xs : List (ℤ × ℤ × ℤ × ℤ)) (j : ℕ) => Nat.rec xs (fun _ acc => tick acc) j
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f → ∀ x ∈ Ioo (0:ℝ) 1, f x=(4+x)/(12-5*x) →
    ∀ y ∈ Ioo (0:ℝ) 1, f y=(4+y)/(12-5*y) → x≠y → ∀ base : ℕ, (walk [(12,7,-4,-5)] base).length=1 →
    ∃ n ≥ base, ∃ t u d e : ℤ,(t,u,d,e) ∈ walk [(12,7,-4,-5)] n ∧
    (let s:=t+u
    let g:=2*d+t+(2*e+u)
    let a:=if 0<g then u else t
    ∀ h : ℕ,(2:ℤ)^h*(2^n*64) ≤ a*s → (a+h*s)*|g| < 2^n*64) ∧ ∀ j : ℕ, walk [(t,t+u,2*d,2*(d+e))] j≠[] ∧ walk [(t+u,u,2*(d+e)+t+u,2*e+u)] j≠[]

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro search obstruction f hf x hx cx y hy cy
  by_contra ne
  obtain ⟨base,one,eliminate⟩ := search
  obtain ⟨n,lo,t,u,d,e,mem,approximation,forever⟩ := obstruction f hf x hx cx y hy cy ne base one
  obtain ⟨j,dead⟩ := eliminate n lo t u d e mem approximation
  exact dead.elim (forever j).1 (forever j).2
end OMA.R_oeis_a048820_R1_H3_R4
