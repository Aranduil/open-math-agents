import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1

/-
# Erdős Problem 78 (`li_strongly_explicit...R1.H1.R1.H1.R1.H1.R1.H2`): 3-way Clean Split

Splits `OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1.H2` into:

- `H1`: Polynomial-time closure toolkit (`CohenPT` combinators, bounded iteration, `ℕ` arithmetic).
- `H2`: Given `H1`, explicit polynomial-time strong Parvaresh–Vardy condenser on flat sources.
- `H3`: Given `H1` and the PV condenser, `nmExt → snmExt` (alternating correlation breaker).
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Finset ComplexityTheory BitstringEncoding

/-- Polynomial-time closure toolkit: combinators, bounded iteration, and arithmetic on `ℕ`. -/
def H1 : Prop :=
  (∀ {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C],
    IsPolyTime (id : A → A) ∧ (∀ c : B, IsPolyTime fun _ : A => c) ∧
    IsPolyTime (@Prod.fst A B) ∧ IsPolyTime (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, IsPolyTime g → IsPolyTime f → IsPolyTime (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, IsPolyTime f → IsPolyTime g → IsPolyTime fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, IsPolyTime b → IsPolyTime f → IsPolyTime g → IsPolyTime fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : A × ℕ × ℕ → ℕ), IsPolyTime l → IsPolyTime p →
      IsPolyTime fun s : A × ℕ × ℕ =>
        (fun t : A × ℕ × ℕ => (t.1, t.2.1 + 1, p t % 2 ^ (((bitEncode t.1).length + 1) ^ 2 + 2)))^[min (l s.1) (bitEncode s.1).length - s.2.1] s)) ∧
  IsPolyTime fun p : ℕ × ℕ =>
    (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)

/-- Explicit polynomial-time strong Parvaresh–Vardy condenser on flat sources, given the toolkit. -/
def H2 : Prop :=
  let P {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y] (f : X → Y) := IsPolyTime f
  let L {X : Type} [BitstringEncoding X] (x : X) := (bitEncode x).length
  let N3 := ℕ × ℕ × ℕ
  ((∀ {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C],
    P (id : A → A) ∧ (∀ c : B, P fun _ : A => c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, P g → P f → P (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, P f → P g → P fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, P b → P f → P g → P fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : A × ℕ × ℕ → ℕ), P l → P p →
      P fun s : A × ℕ × ℕ => (fun t : A × ℕ × ℕ => (t.1, t.2.1 + 1, p t % 2 ^ ((L t.1 + 1) ^ 2 + 2)))^[min (l s.1) (L s.1) - s.2.1] s)) ∧
  P fun p : ℕ × ℕ => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) →
  ∃ pv : N3 × N3 × ℕ → ℕ, P pv ∧
    (∀ k r b m x s u, pv ((k, r, b), (m, x, s), u) < 2 ^ (m * (2 * 3 ^ k))) ∧
    ∀ k r b m w u, let W := 2 * 3 ^ k; let q := 3 ^ r
      1 ≤ m → b ≤ W → W ≤ m * b → w ≤ q * W → q * W + m * W + 2 * W ≤ u.size →
      ∀ A : Finset ℕ, (∀ a ∈ A, a < 2 ^ w) → 1 ≤ A.card →
        let M := 2 ^ (m * b - W)
        ∑ s ∈ range (2 ^ W), ∑ z ∈ range (2 ^ (m * W)),
          (M * (A.filter fun x => pv ((k, r, b), (m, x, s), u) = z).card - A.card)
        ≤ 2 * (2 ^ (m * b) * 2 ^ W + (1 + m * (2 ^ b - 1) * q) * A.card) * M

/-- Conversion `nmExt → snmExt` given the polynomial-time toolkit and the PV condenser. -/
def H3 : Prop :=
 let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f:X→Y):=IsPolyTime f
 let F:=Finset ℕ; let R:=range; let N3:=ℕ×ℕ×ℕ; let N2:=ℕ×ℕ
 let L {X} [BitstringEncoding X] (x:X):=(bitEncode x).length
 ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K:=A×N2
 P (id:A→A) ∧ (∀ c:B, P fun _:A=>c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
 (∀ {g:B→C} {f:A→B}, P g→P f→P (g∘f)) ∧ (∀ {f:A→B} {g:A→C}, P f→P g→P fun x=>(f x,g x)) ∧
 (∀ {b:A→Bool} {f g:A→B}, P b→P f→P g→P fun x=>if b x then f x else g x) ∧
 (∀ (l:A→ℕ) (p:K→ℕ), P l→P p→P fun s:K=>(fun t:K=>(t.1,t.2.1+1,p t%2^((L t.1+1)^2+2)))^[min (l s.1) (L s.1)-s.2.1] s)) ∧
 P fun p:N2=>(p.1+p.2,p.1-p.2,p.1*p.2,p.1/p.2,p.1%p.2,p.1.size,decide (p.1<p.2),decide (p.1=p.2),p.1.testBit p.2))→
 (∃ pv:N3×N3×ℕ→ℕ, P pv ∧ (∀ k r b m x s u, pv ((k,r,b),(m,x,s),u)<2^(m*(2*3^k))) ∧
 ∀ k r b m w u, let W:=2*3^k; let q:=3^r; 1 ≤ m→b ≤ W→W ≤ m*b→w ≤ q*W→q*W+m*W+2*W ≤ u.size→
 ∀ A:F, (∀ a∈A, a<2^w)→1 ≤ A.card→let M:=2^(m*b-W)
 ∑ s∈R (2^W), ∑ z∈R (2^(m*W)), (M*(A.filter fun x=>pv ((k,r,b),(m,x,s),u)=z).card-A.card)
 ≤ 2*(2^(m*b)*2^W+(1+m*(2^b-1)*q)*A.card)*M)→
 (∃ g m e, 1 ≤ g ∧ 1 ≤ m ∧ 1 ≤ e ∧ ∃ E:N3→ℕ, P E ∧ ∀ᶠ n in atTop, let k:=n/m; let h x y:=E (2^n,x,y)
 (∀ x<2^n, ∀ y<2^n, h x y<2^k) ∧ ∀ A B:F, (∀ a∈A, a<2^n)→(∀ b∈B, b<2^n)→2^(n-n/g) ≤ A.card→2^(n-n/g) ≤ B.card→
 ∀ u v:ℕ→ℕ, (∀ x<2^n, u x<2^n)→(∀ y<2^n, v y<2^n)→((∀ x<2^n, u x≠x) ∨ ∀ y<2^n, v y≠y)→
 2^(n/e)*∑ x∈A, ∑ b∈R (2^k), ∑ a∈R (2^k), ((2^k:ℤ)*(B.filter fun y=>h x y=a ∧ h (u x) (v y)=b).card-(B.filter fun y=>h (u x) (v y)=b).card).natAbs ≤ 2*A.card*B.card*2^k)→
 ∀ t c, 1 ≤ t→1 ≤ c→∃ C, 1 ≤ C ∧ ∃ S:N3→Bool, P S ∧ ∀ᶠ w in atTop, let d:=C*Nat.clog 2 w; let Q:=Fin (2^d); let T x y:=S (2^w,x,y)
 ∀ A:F, (∀ a∈A, a<2^w)→w^C ≤ A.card→∀ τ:Fin t→Q→Q, (∀ i y, τ i y≠y)→
 w^c*∑ y:Q, ∑ v:Fin t→Bool, (let G (z:Bool):=(A.filter fun x=>(∀ i, T x (τ i y).val=v i) ∧ T x y.val=z).card; ((G true:ℤ)-G false).natAbs) ≤ 2*A.card*2^d

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1.H2 :=
  fun h1 h2 h3 => h3 h1 (h2 h1)

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1
