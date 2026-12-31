import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Erdős Problem 78 (`li_strongly_explicit...R1.H1.R1.H1`): 3-way Split of Li [Li23b] Lemma 4.1 (`acb`)

Splits `OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1`
(strong non-malleable correlation breaker with advice `acb` for `(d, 0.9 d)` sources) into:

- `H1`: Explicit polynomial-time high-rate (`0.98`) adversarial source-resistant condenser
  (`AdvSRCond` composed with Zuckerman's high-rate condenser).
- `H2`: Explicit polynomial-time 2-sided strong `t`-correlation breaker with `a`-bit advice (`cglCB`).
- `H3`: Li [Li23b] Algorithm 2 combining `H1` and `H2` via inner-product (`bip`), Raz/truncated
  polynomial extractor (`raz`), and XOR folding to obtain `acb`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset ComplexityTheory BitstringEncoding

/-- Explicit polynomial-time high-rate (`0.98`) adversarial source-resistant condenser. -/
def H1 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f : X → Y) := IsPolyTime f
  let F := Finset ℕ; let R := range; let N4 := ℕ × ℕ × ℕ × ℕ
  ∃ D ca cm ce, 1 ≤ D ∧ 1 ≤ ca ∧ 1 ≤ cm ∧ 1 ≤ ce ∧
    ∃ (ln : ℕ → ℕ) (cd : N4 → ℕ), P ln ∧ P cd ∧
      ∀ᶠ n in atTop,
        let m := (ln (2 ^ n)).size - 1
        (n / cm ≤ m ∧ m ≤ n) ∧
        (∀ x < 2 ^ n, ∀ α < 2 ^ (n / ca), ∀ j < D, cd (2 ^ n, x, α, j) < 2 ^ m) ∧
        ∀ α α', α < 2 ^ (n / ca) → α' < 2 ^ (n / ca) → α ≠ α' →
          ∀ f : ℕ → ℕ, (∀ x < 2 ^ n, f x < 2 ^ n) →
            ∃ (Q : F) (S : ℕ → F) (r : ℕ → Fin D) (s' : ℕ → ℕ),
              (∀ q ∈ Q, S q ⊆ R (2 ^ n)) ∧
              (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (S a) (S b)) ∧
              2 ^ (n / ce) * (R (2 ^ n) \ Q.biUnion S).card ≤ 2 ^ n ∧
              ∀ q ∈ Q,
                (∀ x ∈ S q, cd (2 ^ n, f x, α', (r q).val) = s' q) ∧
                ∀ s, 2 ^ (98 * m / 100) * ((S q).filter fun x => cd (2 ^ n, x, α, (r q).val) = s).card ≤ (S q).card

/-- Explicit polynomial-time 2-sided strong `t`-correlation breaker with `a`-bit advice (`cglCB`). -/
def H2 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f : X → Y) := IsPolyTime f
  let R := range; let N4 := ℕ × ℕ × ℕ × ℕ
  ∀ t a cy, 1 ≤ a → 1 ≤ cy →
    ∃ co ce, 1 ≤ co ∧ 1 ≤ ce ∧
      ∃ cb : N4 → ℕ, P cb ∧
        ∀ᶠ d in atTop,
          let m := d / co; let my := d / cy
          (∀ x < 2 ^ d, ∀ y < 2 ^ my, ∀ v < 2 ^ a, cb (2 ^ d, x, y, v) < 2 ^ m) ∧
          ∀ μ : ℕ → ℝ, (∀ x < 2 ^ d, 0 ≤ μ x ∧ (2 : ℝ) ^ (82 * d / 100) * μ x ≤ 1) →
            ∑ x ∈ R (2 ^ d), μ x = 1 →
            ∀ v0 (v : Fin t → ℕ), v0 < 2 ^ a → (∀ j, v j < 2 ^ a ∧ v j ≠ v0) →
              ∀ g f : Fin t → ℕ → ℕ,
                (∀ j x, x < 2 ^ d → g j x < 2 ^ d) →
                (∀ j y, y < 2 ^ my → f j y < 2 ^ my) →
                ∑ y ∈ R (2 ^ my), ∑ zT : Fin t → Fin (2 ^ m), ∑ z ∈ R (2 ^ m),
                  |(∑ x ∈ (R (2 ^ d)).filter fun x => cb (2 ^ d, x, y, v0) = z ∧ ∀ j, cb (2 ^ d, g j x, f j y, v j) = (zT j).val, μ x) -
                   (∑ x ∈ (R (2 ^ d)).filter fun x => ∀ j, cb (2 ^ d, g j x, f j y, v j) = (zT j).val, μ x) / (2 : ℝ) ^ m|
                ≤ 2 * (2 : ℝ) ^ my / (2 : ℝ) ^ (d / ce)

/-- Li [Li23b] Algorithm 2 combining the high-rate `AdvSRCond` and `cglCB` into `acb`. -/
def H3 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f:X→Y):=IsPolyTime f
  let F:=Finset ℕ; let R:=range; let N4:=ℕ×ℕ×ℕ×ℕ
  (∃ D ca cm ce, 1 ≤ D ∧ 1 ≤ ca ∧ 1 ≤ cm ∧ 1 ≤ ce ∧ ∃ (ln:ℕ→ℕ) (cd:N4→ℕ), P ln ∧ P cd ∧ ∀ᶠ n in atTop,
  let m:=(ln (2^n)).size-1; (n/cm ≤ m ∧ m ≤ n) ∧ (∀ x<2^n, ∀ α<2^(n/ca), ∀ j<D, cd (2^n,x,α,j)<2^m) ∧
  ∀ α α', α<2^(n/ca)→α'<2^(n/ca)→α≠α'→∀ f:ℕ→ℕ, (∀ x<2^n, f x<2^n)→∃ (Q:F) (S:ℕ→F) (r:ℕ→Fin D) (s':ℕ→ℕ),
  (∀ q∈Q, S q ⊆ R (2^n)) ∧ (∀ a∈Q, ∀ b∈Q, a≠b→Disjoint (S a) (S b)) ∧ 2^(n/ce)*(R (2^n)\Q.biUnion S).card ≤ 2^n ∧
  ∀ q∈Q, (∀ x∈S q, cd (2^n,f x,α',(r q).val)=s' q) ∧ ∀ s, 2^(98*m/100)*((S q).filter fun x=>cd (2^n,x,α,(r q).val)=s).card ≤ (S q).card)→
  (∀ t a cy, 1 ≤ a→1 ≤ cy→∃ co ce, 1 ≤ co ∧ 1 ≤ ce ∧ ∃ cb:N4→ℕ, P cb ∧ ∀ᶠ d in atTop, let m:=d/co; let my:=d/cy
  (∀ x<2^d, ∀ y<2^my, ∀ v<2^a, cb (2^d,x,y,v)<2^m) ∧ ∀ μ:ℕ→ℝ, (∀ x<2^d, 0 ≤ μ x ∧ (2:ℝ)^(82*d/100)*μ x ≤ 1)→
  ∑ x∈R (2^d), μ x = 1→∀ v0 (v:Fin t→ℕ), v0<2^a→(∀ j, v j<2^a ∧ v j≠v0)→∀ g f:Fin t→ℕ→ℕ,
  (∀ j x, x<2^d → g j x<2^d)→(∀ j y, y<2^my → f j y<2^my)→∑ y∈R (2^my), ∑ zT:Fin t→Fin (2^m), ∑ z∈R (2^m),
  |(∑ x∈(R (2^d)).filter fun x=>cb (2^d,x,y,v0)=z ∧ ∀ j, cb (2^d,g j x,f j y,v j)=(zT j).val, μ x) -
   (∑ x∈(R (2^d)).filter fun x=>∀ j, cb (2^d,g j x,f j y,v j)=(zT j).val, μ x)/(2:ℝ)^m| ≤ 2*(2:ℝ)^my/(2:ℝ)^(d/ce))→
  ∃ ca cm ce, 1 ≤ ca ∧ 1 ≤ cm ∧ 1 ≤ ce ∧ ∃ acb:N4→ℕ, P acb ∧ ∀ᶠ d in atTop, let m:=d/cm
  (∀ x<2^d, ∀ y<2^d, ∀ α<2^(d/ca), acb (2^d,x,y,α)<2^m) ∧ ∀ α α', α<2^(d/ca)→α'<2^(d/ca)→α≠α'→∀ (A B:F) (p1 p2 q1 q2:ℕ→ℕ),
  (∀ x∈A, p1 x<2^d ∧ p2 x<2^d)→(∀ y∈B, q1 y<2^d ∧ q2 y<2^d)→
  (∀ u, 2^(9*d/10)*(A.filter fun x=>p1 x=u).card ≤ A.card)→(∀ v, 2^(9*d/10)*(B.filter fun y=>q1 y=v).card ≤ B.card)→
  2^(d/ce)*∑ y∈B, ∑ w'∈R (2^m), ∑ w∈R (2^m), ((2^m:ℤ)*(A.filter fun x=>acb (2^d,p1 x,q1 y,α)=w ∧ acb (2^d,p2 x,q2 y,α')=w').card
  - (A.filter fun x=>acb (2^d,p2 x,q2 y,α')=w').card).natAbs ≤ 2*A.card*B.card*2^m

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  fun h1 h2 h3 => h3 h1 h2

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
