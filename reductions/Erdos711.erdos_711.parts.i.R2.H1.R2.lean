import OMAReductions.R_Erdos711_erdos_711_parts_i_R2
import Mathlib

/-!
# Smooth half of Erdős 711(i)

Strip all prime powers supported on W. One common CRT shift transports
matchings for the remaining cofactors into an arithmetic progression,
so distinct stripped parts can use the same interval without collisions.
This extends the coprime multiplier idea of @joce (project note 636047).

Group small square parts into adjacent intervals. In each group, deleting
low-degree hits and repeating windows leaves only a weighted expansion
question. A second moment on the first third of the window gives a
size cutoff for any violating family. Both expansion estimates remain open.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R2
open Filter Finset

/-- Weighted expansion for large squarefree families, with every hit shared. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let D := ⌊(n:ℝ)^(δ^2)⌋₊
    let W := primorial (Nat.log 4 q)
    ∀ k ≤ n, ∀ U : Finset ℕ,
      (∀ b ∈ U, 1 ≤ b ∧ b ≤ k ∧ Nat.Coprime W b ∧
        (∀ p : ℕ, p.Prime → p ∣ b → p ≤ Nat.sqrt n) ∧ Squarefree b) →
      q^5 ≤ D*(D+1)*U.card → ∀ r : ℕ,
      let Y := (Icc (r+1) (r+k*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y
      (∀ y ∈ Y, q < (U.filter (· ∣ y)).card) → U.card ≤ q*Y.card

/-- The second case has a large square divisor in every cofactor. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let D := ⌊(n:ℝ)^(δ^2)⌋₊
    let W := primorial (Nat.log 4 q)
    ∀ k ≤ n, ∀ U : Finset ℕ,
      (∀ b ∈ U, 1 ≤ b ∧ b ≤ k ∧ Nat.Coprime W b ∧
        (∀ p : ℕ, p.Prime → p ∣ b → p ≤ Nat.sqrt n) ∧ (∃ s : ℕ, q < s ∧ s^2 ∣ b)) →
      q^5 ≤ D*(D+1)*U.card → ∀ r : ℕ,
      let Y := (Icc (r+1) (r+k*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y
      (∀ y ∈ Y, q < (U.filter (· ∣ y)).card) → U.card ≤ q*Y.card

lemma strip (W d : ℕ) (hd : 0 < d) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a*b=d ∧ Nat.Coprime W b ∧
      ∀ y : ℕ, Nat.Coprime W y → Nat.Coprime a y := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hc : Nat.Coprime W d
    · exact ⟨1,d,by decide,hd,one_mul _,hc,fun y _ => Nat.coprime_one_left y⟩
    obtain ⟨p,hp,hW,t,ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpos : 0 < t := by by_contra! h;rw [show t=0 by omega,mul_zero] at ht;omega
    obtain ⟨a,b,ha,hb,he,hc',hs⟩ := ih t (by rw [ht];exact lt_mul_of_one_lt_left hpos hp.one_lt) hpos
    refine ⟨p*a,b,Nat.mul_pos hp.pos ha,hb,by rw [mul_assoc,he,ht],hc',?_⟩
    exact fun y hy => (hy.of_dvd_left hW).mul_left (hs y hy)

lemma split_label (W q d : ℕ) (hd : 0 < d) :
    let c := fun i : ℕ => if i=0 then 1 else i^2
    ∃ a i b : ℕ, 0 < a ∧ i ≤ q ∧ 0 < b ∧ a*c i*b=d ∧
      (∀ y : ℕ, Nat.Coprime W y → Nat.Coprime a y) ∧
      Nat.Coprime W (c i) ∧ Nat.Coprime W b ∧
      (if i=0 then ∃ s : ℕ, q < s ∧ s^2 ∣ b else Squarefree b) := by
  intro c
  obtain ⟨a,t,ha,ht,he,hc,hs⟩ := strip W d hd
  obtain ⟨b,s,hb,hsp,hm,hb'⟩ := Nat.sq_mul_squarefree_of_pos ht
  by_cases h : s ≤ q
  · rw [← hm] at hc
    simp only [Nat.coprime_mul_iff_right] at hc
    refine ⟨a,s,b,ha,h,hb,?_,hs,?_,hc.2,?_⟩
    · simp only [c,if_neg hsp.ne',mul_assoc,hm,he]
    · simpa only [c,if_neg hsp.ne'] using hc.1
    · simpa only [if_neg hsp.ne'] using hb'
  · refine ⟨a,0,t,ha,Nat.zero_le _,ht,by simpa [c] using he,hs,by simp [c],hc,?_⟩
    simp only [if_true]
    exact ⟨s,by omega,b,hm.symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7684716903e3365eb532020ec03747f6a904bcf/reductions/Erdos711.erdos_711.parts.i.R2.H2.R3.lean
-- Credit: @kumagi. Cubic cutoff following Chen and Korsky (arXiv:2607.26450,
-- Lemma 2.1). Divisor growth and Hall arguments build on Steve Digital
-- (PR #5001) and LAPRAI (PR #5254).
lemma cs (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ S, f x)^2 ≤ S.card * ∑ x ∈ S, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) f

lemma grid (Y : Finset ℕ) (d : ℕ) (hd : 0 < d) (f g : ℕ → ℕ) :
    ((Y ×ˢ Y).filter fun t => f t.1 % d = g t.2 % d).card =
      ∑ r ∈ range d, (Y.filter fun x => f x % d = r).card *
        (Y.filter fun y => g y % d = r).card := by
  simp only [card_filter,sum_product,sum_mul,mul_sum]
  rw [sum_comm (s:=Y) (t:=Y)]
  rw [sum_comm (s:=range d)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s:=range d)]
  apply sum_congr rfl
  intro y _
  simp [Nat.mod_lt _ hd,eq_comm]

lemma residue (Y : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    2*((Y ×ˢ Y).filter fun t => 2*t.1 % d = t.2 % d).card ≤
      ((Y ×ˢ Y).filter fun t => 2*t.1 % d = 2*t.2 % d).card +
      ((Y ×ˢ Y).filter fun t => t.1 % d = t.2 % d).card := by
  rw [grid Y d hd (fun x => 2*x) (fun x => x),grid Y d hd (fun x => 2*x) (fun x => 2*x),
    grid Y d hd (fun x => x) (fun x => x),mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r _
  have aux : ∀ a b : ℕ, 2*(a*b) ≤ a*a+b*b :=
    fun a b => by nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact aux _ _


lemma collision (U Y : Finset ℕ) (r H D c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 2)
    (hy : Y ⊆ Icc (r+1) (r+H))
    (τ : ∀ z, 0 < z → z ≤ 2*H → z.divisors.card ≤ D) :
    (∑ d ∈ U, ((Y ×ˢ Y).filter fun t => c*t.1 % d = c*t.2 % d).card) ≤
      Y.card*(U.card + Y.card*D) := by
  have off {x y : ℕ} (hx : x ∈ Y) (hy' : y ∈ Y) (lt : x < y) :
      (U.filter fun d => c*x % d = c*y % d).card ≤ D := by
    have h := mem_Icc.mp (hy hx)
    have h' := mem_Icc.mp (hy hy')
    have l := Nat.mul_lt_mul_of_pos_left lt hc
    have top : c*y-c*x ≤ 2*H := by
      rw [←Nat.mul_sub_left_distrib]
      exact Nat.mul_le_mul hc' (by omega)
    apply le_trans _ (τ (c*y-c*x) (by omega) top)
    apply card_le_card
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' l.le).mp (mem_filter.mp hd).2,by omega⟩
  simp only [card_filter,sum_product]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ Y, (U.card + Y.card*D) := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      calc
        _ ≤ ∑ y ∈ Y, ((if y=x then U.card else 0) + D) := by
          apply sum_le_sum
          intro y hy'
          rw [←card_filter]
          rcases lt_trichotomy x y with lt|eq|gt
          · exact (off hx hy' lt).trans (Nat.le_add_left ..)
          · subst y
            simp
          · apply le_trans _ ((off hy' hx gt).trans (Nat.le_add_left ..))
            exact card_le_card fun d h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.symm⟩
        _ = _ := by simp [sum_add_distrib,hx]
    _ = _ := by simp

lemma path_bound (U X Y : Finset ℕ) (r H q D : ℕ)
    (hu : ∀ e ∈ U, 0 < e)
    (hy : Y ⊆ Icc (r+1) (r+H))
    (τ : ∀ z, 0 < z → z ≤ 2*H → z.divisors.card ≤ D)
    (more : ∀ u ∈ X, ∀ e ∈ U, e ∣ u → ∀ j ∈ Icc 1 q, u+j*e ∈ Y ∧ u+2*(j*e) ∈ Y) :
    (∑ u ∈ X, (U.filter (· ∣ u)).card ^ 2) * q ≤
      Y.card*(U.card + Y.card*D)*D := by
  let A := fun u => U.filter (· ∣ u)
  let P := X.sigma fun u => (A u ×ˢ A u) ×ˢ Icc 1 q
  let B := fun d => (Y ×ˢ Y).filter fun t => 2*t.1 % d = t.2 % d
  let W := U.sigma fun d => (B d).sigma fun t =>
    U.filter fun e => t.1 < t.2 ∧ e ∣ t.2-t.1
  let f : (Σ _u : ℕ, (ℕ × ℕ) × ℕ) → (Σ _d : ℕ, Σ _t : ℕ × ℕ, ℕ) :=
    fun z => ⟨z.2.1.1, (z.1+z.2.2*z.2.1.2,z.1+2*(z.2.2*z.2.1.2)),z.2.1.2⟩
  have low : P.card ≤ W.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨u,⟨d,e⟩,j⟩ hz
      change Sigma.mk u ((d,e),j) ∈ P at hz
      simp only [P,A,mem_sigma,mem_product,mem_filter] at hz
      obtain ⟨hx,⟨⟨hd,dv⟩,⟨he,ev⟩⟩,hj⟩ := hz
      obtain ⟨hm,hw⟩ := more u hx e he ev j hj
      have pos := Nat.mul_pos (mem_Icc.mp hj).1 (hu e he)
      change f ⟨u, (d,e), j⟩ ∈ W
      simp only [f,W,B,mem_sigma,mem_product,mem_filter]
      refine ⟨hd,⟨⟨hm,hw⟩,?_⟩,he,by omega,?_⟩
      · rw [show 2*(u+j*e) = (u+2*(j*e))+u by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv]
        simp
      · rw [show u+2*(j*e)-(u+j*e) = j*e by omega]
        exact dvd_mul_left _ _
    · rintro ⟨u,⟨d,e⟩,j⟩ hz ⟨v,⟨b,c⟩,k⟩ _ eq
      have he : e ∈ U := (mem_filter.mp (mem_product.mp (mem_product.mp
        (mem_sigma.mp (show Sigma.mk u ((d,e),j) ∈ P from hz)).2).1).2).1
      have a := congrArg (fun z => z.1) eq
      have h := congrArg (fun z => z.2.1.1) eq
      have g := congrArg (fun z => z.2.1.2) eq
      have s := congrArg (fun z => z.2.2) eq
      dsimp [f] at a h g s
      subst b
      subst c
      have ej := Nat.eq_of_mul_eq_mul_right (hu e he) (show j*e=k*e by omega)
      have uv : u=v := by omega
      subst k
      subst v
      rfl
  have hP : P.card = (∑ u ∈ X, (U.filter (· ∣ u)).card ^ 2) * q := by
    simp [P,A,card_sigma,card_product,sq,sum_mul]
  have hW : W.card ≤ (∑ d ∈ U, (B d).card)*D := by
    rw [show W.card = _ from card_sigma U _,sum_mul]
    apply sum_le_sum
    intro d _
    rw [card_sigma]
    calc
      _ ≤ ∑ _t ∈ B d, D := by
        apply sum_le_sum
        intro t ht
        by_cases lt : t.1 < t.2
        · have hh := mem_product.mp (mem_filter.mp ht).1
          have hl := mem_Icc.mp (hy hh.1)
          have hr := mem_Icc.mp (hy hh.2)
          apply le_trans _ (τ (t.2-t.1) (by omega) (by omega))
          exact card_le_card fun e h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2.2,by omega⟩
        · simp [lt]
      _ = _ := by simp
  have hB : (∑ d ∈ U, (B d).card) ≤ Y.card*(U.card + Y.card*D) := by
    have l := sum_le_sum (s:=U) (fun d hd => residue Y d (hu d hd))
    rw [←mul_sum,sum_add_distrib] at l
    have x := collision U Y r H D 2 (by decide) (by decide) hy τ
    have y := collision U Y r H D 1 (by decide) (by decide) hy τ
    simp only [one_mul] at y
    dsimp [B]
    omega
  rw [←hP]
  exact low.trans (hW.trans (Nat.mul_le_mul_right _ hB))

namespace DivisorGrowth

open Real
open scoped Topology

private theorem pointwise (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 0 < y →
      (y.divisors.card : ℝ) ≤ C*(y:ℝ)^ε := by
  have grow : Tendsto (fun p : ℕ => (p:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grow.eventually_ge_atTop (2:ℝ))
  let b := (2:ℝ)^ε-1
  have bp : 0 < b := by
    dsimp [b]
    have h := rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) he
    simpa using h
  let C := 1+b⁻¹
  have C1 : 1 ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr bp.le)
  have Cb : 1 ≤ C*b := by
    dsimp [C]
    rw [add_mul,one_mul,inv_mul_cancel₀ bp.ne']
    linarith
  refine ⟨C^K,pow_pos (zero_lt_one.trans_le C1) _,?_⟩
  intro y hy
  let P := y.primeFactors
  let W (p : ℕ) := (p:ℝ)^ε
  let u (p : ℕ) : ℝ := if p<K then C else 1
  have hb (p : ℕ) (hp : p ∈ P) : (2:ℝ)^ε ≤ W p :=
    rpow_le_rpow (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) he.le
  have term (p : ℕ) (hp : p ∈ P) :
      (y.factorization p : ℝ)+1 ≤ u p*(W p)^y.factorization p := by
    have Wp : 0 ≤ W p := by dsimp [W]; positivity
    have hbig := hb p hp
    have bern := one_add_mul_sub_le_pow (show -1 ≤ W p by linarith) (y.factorization p)
    have ep : (0:ℝ) ≤ y.factorization p := by positivity
    by_cases small : p<K
    · rw [show u p = C by simp [u,small]]
      have hh : 1 ≤ C*(W p-1) := Cb.trans (mul_le_mul_of_nonneg_left
        (show b ≤ W p-1 by dsimp [b]; linarith) (zero_le_one.trans C1))
      have eHH := mul_le_mul_of_nonneg_left hh ep
      have eBern := mul_le_mul_of_nonneg_left bern (zero_le_one.trans C1)
      nlinarith only [C1,eHH,eBern]
    · simp only [u, if_neg small, one_mul]
      have ht : 2 ≤ W p := hK p (le_of_not_gt small)
      nlinarith only [bern,mul_nonneg ep (show 0 ≤ W p-2 by linarith)]
  have uj : ∏ p ∈ P, u p ≤ C^K := by
    let small := P.filter (fun p => p<K)
    have hh : small ⊆ range K := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    have hc : small.card ≤ K := by simpa using card_le_card hh
    calc
      _ = ∏ _p ∈ small, C := by
        symm
        exact prod_filter (s := P) (fun p => p<K) (fun _ => C)
      _ = C^small.card := prod_const _
      _ ≤ C^K := pow_le_pow_right₀ C1 hc
  have wprod : (∏ p ∈ P, (W p)^y.factorization p) = (y:ℝ)^ε := by
    trans ∏ p ∈ P, ((p:ℝ)^y.factorization p)^ε
    · apply prod_congr rfl
      intro p _
      exact rpow_pow_comm (show (0:ℝ) ≤ p by positivity) _ _
    rw [finsetProd_rpow _ _ (fun _ _ => by positivity)]
    have eq : (∏ p ∈ P, (p:ℝ)^y.factorization p) = (y:ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hy.ne').symm
    rw [eq]
  calc
    (y.divisors.card:ℝ) = ∏ p ∈ P, ((y.factorization p:ℝ)+1) := by
      rw [Nat.card_divisors hy.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ P, u p*(W p)^y.factorization p :=
      prod_le_prod (fun _ _ => by positivity) term
    _ = (∏ p ∈ P,u p)*(y:ℝ)^ε := by rw [prod_mul_distrib,wprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right uj (rpow_nonneg (by positivity) _)

theorem uniform (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 0 < y → y ≤ n^3 →
    (y.divisors.card : ℝ) ≤ (n:ℝ)^δ := by
  let ε := δ/6
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,hb⟩ := pointwise ε he
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C] with n hn y hy hyn
  have hpow : (y:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hyn
  have hp : ((n:ℝ)^3)^ε = (n:ℝ)^(δ/2) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    dsimp [ε]
    ring
  calc
    _ ≤ C*(y:ℝ)^ε := hb y hy
    _ ≤ C*((n:ℝ)^3)^ε := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hpow he.le) hC.le
    _ = C*(n:ℝ)^(δ/2) := by rw [hp]
    _ ≤ (n:ℝ)^(δ/2)*(n:ℝ)^(δ/2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by
      rw [← rpow_add' (by positivity) (by linarith : δ/2+δ/2 ≠ 0), show δ/2+δ/2=δ by ring]

end DivisorGrowth


/-- Each divisor has at least q distinct multiples in a window of length nq. -/
lemma many_multiples (r n q : ℕ) (U : Finset ℕ)
    (hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n) :
    ∀ d ∈ U, q ≤ (((Finset.Icc (r+1) (r+n*q)).filter
      (fun y => ∃ k ∈ U, k ∣ y)).filter (d ∣ ·)).card := by
  classical
  let I := Finset.Icc (r+1) (r+n*q)
  intro d hd
  change q ≤ ((I.filter (fun y => ∃ k ∈ U, k ∣ y)).filter (d ∣ ·)).card
  obtain ⟨hd0, hdn⟩ := hU d hd
  let g (j : ℕ) := (r / d + 1 + j) * d
  have hg : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hij
    omega
  rw [← Finset.card_range q, ← Finset.card_image_of_injective _ hg]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hjq := Finset.mem_range.mp hj
  have hdiv : d ∣ g j := dvd_mul_left _ _
  have hlo := Nat.mod_lt r (by omega : 0 < d)
  have heq := Nat.mod_add_div r d
  rw [Nat.mul_comm d (r/d)] at heq
  have hmul : (j+1)*d ≤ q*n := Nat.mul_le_mul (by omega) hdn
  have hin : g j ∈ I := by
    apply Finset.mem_Icc.mpr
    dsimp [g]
    rw [show r/d+1+j = r/d+(j+1) by omega, Nat.add_mul]
    rw [Nat.mul_comm q n] at hmul
    constructor
    · have := Nat.mul_le_mul_right d (show 1 ≤ j+1 by omega)
      simp only [one_mul] at this
      omega
    · omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hin, d, hd, hdiv⟩, hdiv⟩


/-- The weighted obstruction only uses bounds on divisors of small differences,
even when the shift is arbitrarily large. -/
theorem cubic (r n q D : ℕ) (U : Finset ℕ)
    (hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n)
    (τ : ∀ z, 0 < z → z ≤ 2*(n*(3*q)) → z.divisors.card ≤ D)
    (hq : 0 < q) (fail : q*((Icc (r+1) (r+n*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y).card < U.card) :
    q^5 ≤ D*(D+1)*U.card := by
  let X := (Icc (r+1) (r+n*q)).filter fun y => ∃ d ∈ U, d ∣ y
  let Y := (Icc (r+1) (r+n*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y
  change q*Y.card < U.card at fail
  have yle : Y.card ≤ U.card := (Nat.le_mul_of_pos_left _ hq).trans fail.le
  have sub : X ⊆ Y := by
    intro u h
    obtain ⟨hu,e⟩ := mem_filter.mp h
    obtain ⟨l,w⟩ := mem_Icc.mp hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,w.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n (by omega)) _)⟩,e⟩
  let f := fun u => (U.filter (· ∣ u)).card
  have hi : (∑ u ∈ X, f u^2)*q ≤ Y.card*(U.card + Y.card*D)*D := by
    apply path_bound U X Y r (n*(3*q)) q D (fun e he => (hU e he).1) (filter_subset ..) τ
    intro u hx e he dv j hj
    have l := mem_Icc.mp (mem_filter.mp hx).1
    have je : j*e ≤ n*q := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul (mem_Icc.mp hj).2 (hU e he).2
    have eq : n*(3*q) = 3*(n*q) := by ring
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e,he,dvd_add dv (dvd_mul_left ..)⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e,he,dvd_add dv (dvd_mul_of_dvd_right (dvd_mul_left ..) _)⟩⟩
  have inc : U.card*q ≤ ∑ u ∈ X, f u := by
    have l := sum_le_sum (s:=U) (many_multiples r n q U hU)
    simp only [card_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at l
    dsimp [f,X]
    simp only [card_filter]
    rwa [sum_comm]
  have lo : (U.card*q)^2 ≤ Y.card * ∑ u ∈ X, f u^2 :=
    (Nat.pow_le_pow_left inc 2).trans ((cs X f).trans (Nat.mul_le_mul_right _ (card_le_card sub)))
  apply Nat.le_of_mul_le_mul_left (c:=U.card^2) _ (pow_pos (by omega) _)
  calc
    _ = ((U.card*q)^2*q)*q^2 := by ring
    _ ≤ (Y.card*((∑ u ∈ X, f u^2)*q))*q^2 := by rw [← mul_assoc Y.card]; gcongr
    _ ≤ (Y.card*(Y.card*(U.card+Y.card*D)*D))*q^2 := by gcongr
    _ = (q*Y.card)^2*(U.card+Y.card*D)*D := by ring
    _ ≤ U.card^2*(U.card+U.card*D)*D := by gcongr
    _ = _ := by ring

lemma match_residue (n r q : ℕ) (P : ℕ → Prop)
    (hHall : ∀ U : Finset ℕ,
      (∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ P d) →
      U.card ≤ ((Finset.Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ U, d ∣ y)).card) :
    ∃ a : Fin n → ℕ,
      Set.InjOn a {i | P (i.val+1)} ∧
      ∀ i : Fin n, (P (i.val+1)) →
        r < a i ∧ a i ≤ r+n*q ∧ (i.val+1) ∣ a i := by
  classical
  let R := {i : Fin n | P (i.val+1)}
  let val (i : R) := i.val.val+1
  have hval : Function.Injective val := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_right_cancel hij
  let I := Finset.Icc (r+1) (r+n*q)
  let T (i : R) := I.filter (val i ∣ ·)
  have hex : ∀ t : Finset R, t.card ≤ (t.biUnion T).card := by
    intro t
    let U := t.image val
    have hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ P d := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), i.val.isLt, i.property⟩
    have hc : U.card = t.card := Finset.card_image_of_injective t hval
    rw [← hc]
    apply (hHall U hU).trans
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyI,d,hd,hdy⟩ := Finset.mem_filter.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_biUnion.mpr ⟨i,hi, Finset.mem_filter.mpr ⟨hyI,hdy⟩⟩
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hex
  let a (i : Fin n) := if hi : i ∈ R then f ⟨i,hi⟩ else 0
  refine ⟨a, ?_, ?_⟩
  · intro i hi j hj hij
    change i ∈ R at hi
    change j ∈ R at hj
    have he : f ⟨i,hi⟩ = f ⟨j,hj⟩ := by simpa [a, hi, hj] using hij
    exact congrArg Subtype.val (hf he)
  · intro i hi
    change i ∈ R at hi
    obtain ⟨hI,hd⟩ := Finset.mem_filter.mp (ht ⟨i,hi⟩)
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hI
    simpa [a,hi,val] using (show r < f ⟨i,hi⟩ ∧ f ⟨i,hi⟩ ≤ r+n*q ∧ (i.val+1) ∣ f ⟨i,hi⟩
      from ⟨hl,hu,hd⟩)


lemma range_bound {n q : ℕ} {δ : ℝ} (hn : 6 ≤ n) (hd : δ ≤ 1)
    (hq : (q:ℝ) ≤ (n:ℝ)^δ) : 2*(n*(3*q)) ≤ n^3 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have l : q ≤ n := by
    have v := hq.trans (Real.rpow_le_rpow_of_exponent_le h hd)
    rw [Real.rpow_one] at v
    exact_mod_cast v
  calc
    _ = 6*n*q := by ring
    _ ≤ n*n*n := by gcongr
    _ = _ := by ring
lemma join_windows (U : Finset ℕ) (m w h : ℕ) :
    ((Icc (m+1) (m+w)).filter fun y => ∃ d ∈ U, d ∣ y).card +
    ((Icc (m+w+1) (m+w+h)).filter fun y => ∃ d ∈ U, d ∣ y).card ≤
    ((Icc (m+1) (m+(w+h))).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  rw [←card_union_of_disjoint]
  · apply card_le_card
    intro y hy
    rcases mem_union.mp hy with l|l <;>
      obtain ⟨a,b⟩ := mem_filter.mp l <;> rw [mem_Icc] at a <;>
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),b⟩
  · apply disjoint_left.mpr
    intro y hy hz
    have := mem_Icc.mp (mem_filter.mp hy).1
    have := mem_Icc.mp (mem_filter.mp hz).1
    omega

lemma repeat_windows (U : Finset ℕ) (m h a : ℕ)
    (many : ∀ r, a ≤ ((Icc (r+1) (r+h)).filter fun y => ∃ d ∈ U, d ∣ y).card) (k : ℕ) :
    k*a ≤ ((Icc (m+1) (m+k*h)).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (Nat.add_le_add ih (many (m+k*h))).trans (join_windows U m (k*h) h)

/-- Delete the neighbors of any point with at most q incidences.
Then concatenate q windows to turn the resulting weighted bound into Hall. -/
theorem clear_window (k q : ℕ) (hq : 0 < q) (P : ℕ → Prop)
    (test : ∀ U : Finset ℕ, (∀ b ∈ U, 1 ≤ b ∧ b ≤ k ∧ P b) → ∀ r : ℕ,
      let Y := (Icc (r+1) (r+k*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y
      (∀ y ∈ Y, q < (U.filter (· ∣ y)).card) → U.card ≤ q*Y.card)
    (r : ℕ) (U : Finset ℕ) (hU : ∀ b ∈ U, 1 ≤ b ∧ b ≤ k ∧ P b) :
    U.card ≤ ((Icc (r+1) (r+k*(3*(q*q)))).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  let N := fun (s : ℕ) (V : Finset ℕ) => (Icc (s+1) (s+k*(3*q))).filter fun y => ∃ d ∈ V, d ∣ y
  have many (s : ℕ) (V : Finset ℕ) (sub : V ⊆ U) : V.card ≤ q*(N s V).card := by
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      by_contra! fail
      apply fail.not_ge
      apply test V (fun b hb => hU b (sub hb)) s
      intro y hy
      change y ∈ N s V at hy
      by_contra! hlow
      let T := V.filter fun d => ¬ d ∣ y
      have ht : T ⊂ V := by
        refine ⟨filter_subset ..,?_⟩
        obtain ⟨d,hd,hdy⟩ := (mem_filter.mp hy).2
        exact fun h => (mem_filter.mp (h hd)).2 hdy
      have ind := ih T ht (ht.1.trans sub)
      have hs : N s T ⊂ N s V := by
        constructor
        · intro z hz
          obtain ⟨h, d,hd,hdz⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨h,d,ht.1 hd,hdz⟩
        · intro h
          obtain ⟨_,d,hd,hdy⟩ := mem_filter.mp (h hy)
          exact (mem_filter.mp hd).2 hdy
      have mult := Nat.mul_le_mul_left q (card_lt_card hs)
      rw [Nat.mul_succ] at mult
      have eq : (V.filter (· ∣ y)).card + T.card = V.card := card_filter_add_card_filter_not _
      omega
  let a := (U.card+q-1)/q
  have h1 : U.card ≤ q*a := by
    have := Nat.mod_add_div (U.card+q-1) q
    have := Nat.mod_lt (U.card+q-1) hq
    unfold a
    omega
  have h2 (s) : a ≤ (N s U).card := by
    have hm := many s U (Subset.refl U)
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.succ_mul,mul_comm _ q]
    omega
  rw [show k*(3*(q*q))=q*(k*(3*q)) by ring]
  exact h1.trans (repeat_windows U r _ a h2 q)

lemma common_shift (W u k : ℕ) :
    ∃ r : ℕ, ∀ b : ℕ, 0 < b → b ≤ k → Nat.Coprime W b → W*r ≡ u [MOD b] := by
  let S := (Icc 1 k).filter (Nat.Coprime W)
  let M := ∏ b ∈ S, b
  have hc : Nat.Coprime W M := Nat.coprime_prod_right_iff.mpr
    (fun b hb => (mem_filter.mp hb).2)
  obtain ⟨v,hv,he⟩ := Nat.chineseRemainder hc 0 u
  obtain ⟨r,hr⟩ := Nat.modEq_zero_iff_dvd.mp hv
  refine ⟨r,?_⟩
  intro b hb hbk hco
  rw [← hr]
  exact he.of_dvd (dvd_prod_of_mem (fun i => i) (show b ∈ S from
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,hbk⟩,hco⟩))

lemma affine {W n q : ℕ} (hw : 0 < W) (P : ℕ → Prop)
    (hall : ∀ k ≤ n, ∀ r : ℕ, ∀ U : Finset ℕ,
      (∀ b ∈ U, 1 ≤ b ∧ b ≤ k ∧ Nat.Coprime W b ∧ P b) →
      U.card ≤ ((Icc (r+1) (r+k*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y).card)
    (A m : ℕ) (ha : 0 < A) :
    let T := {b : ℕ | 0 < b ∧ A*b ≤ n ∧ Nat.Coprime W b ∧ P b}
    ∃ f : ℕ → ℕ, Set.InjOn f T ∧ ∀ b ∈ T,
      m < A*f b ∧ A*f b ≤ m+n*(1+W*(3*q)) ∧ b ∣ f b ∧ Nat.Coprime W (f b) := by
  classical
  intro T
  let k := n/A
  let z := m/(A*W)
  let u := W*z+1
  obtain ⟨r,hr⟩ := common_shift W u k
  obtain ⟨g,hi,ho⟩ := match_residue k r (3*q) (fun b => Nat.Coprime W b ∧ P b)
    (hall k (Nat.div_le_self _ _) r)
  have le (b) (hb : b ∈ T) : b-1 < k := by
    have h : b ≤ k := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm];exact hb.2.1)
    have := hb.1
    omega
  let j (b) (hb : b ∈ T) : Fin k := ⟨b-1,le b hb⟩
  have je (b) (hb : b ∈ T) : (j b hb).val+1 = b := Nat.sub_add_cancel hb.1
  let F (b : ℕ) := if h : b ∈ T then g (j b h) else 0
  have good (b) (hb : b ∈ T) : r < F b ∧ F b ≤ r+k*(3*q) ∧ b ∣ F b := by
    have hh := ho (j b hb) (by rw [je b hb];exact hb.2.2)
    rw [je b hb] at hh
    simpa only [F,dif_pos hb] using hh
  refine ⟨fun b => u + W*(F b-r),?_,?_⟩
  · intro b hb c hc h
    have hbc := Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel h)
    have eq : F b=F c := by have := (good b hb).1;have := (good c hc).1;omega
    simp only [F,dif_pos hb,dif_pos hc] at eq
    have e : j b hb = j c hc := hi
      (by simp only [Set.mem_ofPred_eq,je];exact hb.2.2)
      (by simp only [Set.mem_ofPred_eq,je];exact hc.2.2) eq
    exact (je b hb).symm.trans ((congrArg (fun i : Fin k => i.val+1) e).trans (je c hc))
  · intro b hb
    obtain ⟨hl,hu,hbF⟩ := good b hb
    have hn : A ≤ n := (Nat.le_mul_of_pos_right _ hb.1).trans hb.2.1
    refine ⟨?_,?_,?_,?_⟩
    · have hh : m < z*(A*W)+A*W := Nat.lt_div_mul_add (by positivity)
      apply hh.trans_le
      have h' := Nat.mul_le_mul_left (A*W) (show 1 ≤ F b-r by omega)
      unfold u
      nlinarith
    · have h₁ : A*W*z ≤ m := Nat.mul_div_le _ _
      have h₂ : A*(F b-r) ≤ n*(3*q) := by
        calc
          _ ≤ A*(k*(3*q)) := Nat.mul_le_mul_left _ (by omega)
          _ = A*k*(3*q) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      unfold u
      nlinarith [Nat.mul_le_mul_left W h₂]
    · have hh := hr b hb.1 ((Nat.le_div_iff_mul_le ha).mpr
        (by rw [mul_comm];exact hb.2.1)) hb.2.2.1
      apply Nat.modEq_zero_iff_dvd.mp
      apply (hh.symm.add_right (W*(F b-r))).trans
      rw [← mul_add,Nat.add_sub_of_le hl.le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hbF _)
    · change Nat.Coprime W (u+W*(F b-r))
      rw [show u+W*(F b-r) = W*(z+(F b-r))+1 by unfold u;ring]
      simp

theorem assemble {W n q : ℕ} (hw : 0 < W)
    (hall : ∀ i : ℕ, ∀ k ≤ n, ∀ r : ℕ, ∀ U : Finset ℕ,
      (∀ b ∈ U, 1 ≤ b ∧ b ≤ k ∧ Nat.Coprime W b ∧
        (∀ p : ℕ, p.Prime → p ∣ b → p ≤ Nat.sqrt n) ∧
        (if i=0 then ∃ s : ℕ, q < s ∧ s^2 ∣ b else Squarefree b)) →
      U.card ≤ ((Icc (r+1) (r+k*(3*(q*q)))).filter fun y => ∃ d ∈ U, d ∣ y).card)
    (m : ℕ) :
    let H := n*(1+W*(3*(q*q)))
    let S := {j : Fin n | ∀ p : ℕ, p.Prime → p ∣ j.val+1 → p ≤ Nat.sqrt n}
    ∃ g : Fin n → ℕ, Set.InjOn g S ∧ ∀ j ∈ S,
      m < g j ∧ g j ≤ m+(q+1)*H ∧ (j.val+1) ∣ g j := by
  classical
  intro H S
  let c := fun i : ℕ => if i=0 then 1 else i^2
  have cp (i) : 0 < c i := by unfold c;split <;> first | decide | positivity
  let P := fun i b : ℕ => (∀ p : ℕ, p.Prime → p ∣ b → p ≤ Nat.sqrt n) ∧
    (if i=0 then ∃ s : ℕ, q < s ∧ s^2 ∣ b else Squarefree b)
  let T := fun a i : ℕ => {b : ℕ | 0 < b ∧ a*c i*b ≤ n ∧ Nat.Coprime W b ∧ P i b}
  have fam (a i : ℕ) (ha : 0 < a) :
      ∃ f : ℕ → ℕ, Set.InjOn f (T a i) ∧ ∀ b ∈ T a i,
        m+i*H < a*c i*f b ∧ a*c i*f b ≤ m+i*H+H ∧ b ∣ f b ∧ Nat.Coprime W (f b) :=
    affine (q:=q*q) hw (P i) (hall i) (a*c i) (m+i*H) (Nat.mul_pos ha (cp i))
  choose! f hf using fam
  have parts (j : Fin n) := split_label W q (j.val+1) (Nat.succ_pos _)
  dsimp only at parts
  choose a i b h using parts
  have mem (j) (hj : j ∈ S) : b j ∈ T (a j) (i j) := by
    obtain ⟨_,_,hb,he,_,_,hc,ht⟩ := h j
    change a j*c (i j)*b j=j.val+1 at he
    exact ⟨hb,he.le.trans j.isLt,hc,fun p hp hd => hj p hp
      (hd.trans (he ▸ dvd_mul_left _ _)),ht⟩
  let g (j : Fin n) := a j*c (i j)*f (a j) (i j) (b j)
  have good (j) (hj : j ∈ S) := (hf (a j) (i j) (h j).1).2 _ (mem j hj)
  refine ⟨g,?_,?_⟩
  · have ord (j k) (hj : j ∈ S) (hk : k ∈ S) (hl : i j < i k) : g j < g k := by
      have he := Nat.mul_le_mul_right H hl
      rw [Nat.succ_mul] at he
      exact (good j hj).2.1.trans_lt ((by omega : m+i j*H+H ≤ m+i k*H).trans_lt (good k hk).1)
    have dv (j k) (hk : k ∈ S) (he : g j = g k) : a j ∣ a k := by
      have hs := (h j).2.2.2.2.1
      have hc : Nat.Coprime W (c (i k)) := (h k).2.2.2.2.2.1
      have hh := hs _ (hc.mul_right (good k hk).2.2.2)
      apply hh.dvd_of_dvd_mul_right
      rw [← mul_assoc]
      change a j ∣ g k
      rw [← he]
      unfold g
      rw [mul_assoc]
      exact dvd_mul_right _ _
    intro j hj k hk he
    have ei : i j = i k := le_antisymm (not_lt.mp (fun hl => (ord k j hk hj hl).ne he.symm))
      (not_lt.mp (fun hl => (ord j k hj hk hl).ne he))
    have ea := Nat.dvd_antisymm (dv j k hk he) (dv k j hj he.symm)
    have mj := mem j hj
    have hj' : a j*c (i j)*b j=j.val+1 := (h j).2.2.2.1
    have hk' : a k*c (i k)*b k=k.val+1 := (h k).2.2.2.1
    unfold g at he
    rw [ea,ei] at he mj hj'
    have eb := (hf (a k) (i k) (h k).1).1 mj (mem k hk)
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (h k).1 (cp _)) he)
    rw [eb] at hj'
    exact Fin.ext (Nat.add_right_cancel (hj'.symm.trans hk'))
  · intro j hj
    obtain ⟨hl,hu,hd,_⟩ := good j hj
    have hh := Nat.mul_le_mul_right H (Nat.succ_le_succ (h j).2.1)
    rw [Nat.succ_mul (i j)] at hh
    refine ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hl,hu.trans (by rw [add_assoc];exact Nat.add_le_add_left hh _),?_⟩
    have he : a j*c (i j)*b j=j.val+1 := (h j).2.2.2.1
    rw [← he]
    exact Nat.mul_dvd_mul_left _ hd

lemma budget {n q W : ℕ} {δ ε : ℝ} (hn : 1 ≤ n) (big : 9 ≤ (n:ℝ)^δ)
    (hq : (q:ℝ) ≤ (n:ℝ)^δ) (hw : W ≤ q) (he : 5*δ ≤ ε) :
    (((q+1)*(n*(1+W*(3*(q*q))))+1:ℕ):ℝ) ≤ (n:ℝ)^(1+ε) := by
  let x := (n:ℝ)^δ
  have hx : 9 ≤ x := big
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hw' : (W:ℝ) ≤ x := le_trans (by exact_mod_cast hw) hq
  have a : (q:ℝ)+1 ≤ 2*x := by change (q:ℝ) ≤ x at hq;linarith
  have b : (1:ℝ)+W*(3*(q*q)) ≤ 4*x^3 := by
    have b' : (W:ℝ)*(3*(q*q)) ≤ x*(3*(x*x)) := by gcongr
    have hx3 : 1 ≤ x^3 := one_le_pow₀ (by linarith)
    linarith
  have c : 1 ≤ (n:ℝ)*x^4 := one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by linarith))
  push_cast
  calc
    _ ≤ 2*x*((n:ℝ)*(4*x^3))+1 := by gcongr
    _ ≤ 9*n*x^4 := by linarith
    _ ≤ x*n*x^4 := by gcongr
    _ = (n:ℝ)^(1+5*δ) := by
      unfold x
      rw [show 1+5*δ = 1+(δ+(δ+(δ+(δ+δ)))) by ring,Real.rpow_add hp,Real.rpow_add hp,
        Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h (by linarith)

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2.H1 := by
  classical
  intro single rich ε he
  let δ := min (ε/5) (1/3)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have third : δ ≤ 1/3 := min_le_right _ _
  have small : 5*δ ≤ ε := by
    have := min_le_left (ε/5) (1/3 : ℝ)
    dsimp [δ]
    linarith
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [single δ hd third,rich δ hd third,DivisorGrowth.uniform (δ^2) (by positivity),
    grow.eventually_ge_atTop 9,eventually_ge_atTop (6:ℕ)] with n s t ht big hn m
  let q := ⌊(n:ℝ)^δ⌋₊
  let D := ⌊(n:ℝ)^(δ^2)⌋₊
  have hq : (q:ℝ) ≤ (n:ℝ)^δ := Nat.floor_le (by positivity)
  have span := range_bound hn (by linarith : δ ≤ 1) hq
  have τ : ∀ z, 0 < z → z ≤ 2*(n*(3*q)) → z.divisors.card ≤ D :=
    fun z hz l => Nat.le_floor (ht z hz (l.trans span))
  have qpos : 0 < q := by
    have hl : (n:ℝ)^δ < (q:ℝ)+1 := Nat.lt_floor_add_one _
    by_contra! h
    rw [show q=0 by omega,Nat.cast_zero] at hl
    linarith
  let W := primorial (Nat.log 4 q)
  have hw : W ≤ q := (primorial_le_four_pow (Nat.log 4 q)).trans (Nat.pow_log_le_self 4 qpos.ne')
  have hall : ∀ i : ℕ, ∀ k ≤ n, ∀ r : ℕ, ∀ U : Finset ℕ,
      (∀ b ∈ U, 1 ≤ b ∧ b ≤ k ∧ Nat.Coprime W b ∧
        (∀ p : ℕ, p.Prime → p ∣ b → p ≤ Nat.sqrt n) ∧
        (if i=0 then ∃ s : ℕ, q < s ∧ s^2 ∣ b else Squarefree b)) →
      U.card ≤ ((Icc (r+1) (r+k*(3*(q*q)))).filter fun y => ∃ d ∈ U, d ∣ y).card := by
    intro i k hk r U hU
    apply clear_window k q qpos (fun b => Nat.Coprime W b ∧
      (∀ p : ℕ, p.Prime → p ∣ b → p ≤ Nat.sqrt n) ∧
      (if i=0 then ∃ s : ℕ, q < s ∧ s^2 ∣ b else Squarefree b)) ?_ r U hU
    intro V hv r'
    dsimp only
    intro crowded
    by_contra! fail
    have cut := cubic r' k q D V (fun d hd => ⟨(hv d hd).1,(hv d hd).2.1⟩)
      (fun z hz hle => τ z hz (hle.trans (by gcongr))) qpos fail
    apply fail.not_ge
    by_cases hi : i=0
    · apply t k hk V _ cut r' crowded
      simpa only [hi,if_true] using hv
    · apply s k hk V _ cut r' crowded
      simpa only [if_neg hi] using hv
  obtain ⟨g,inj,hg⟩ := assemble (W:=W) (primorial_pos _) hall m
  refine ⟨_,budget (by omega : 1 ≤ n) big hq hw small,g,inj,?_⟩
  intro j hj
  obtain ⟨lo,up,hdv⟩ := hg j hj
  exact ⟨lo,by rw [← add_assoc]; exact Nat.lt_succ_of_le up,hdv⟩

end OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R2
