import FormalConjectures.OEIS.«153330»

/-!
# A bound on the incoming weight for Collatz step differences
Credit: @ilpoli

H1 is Gao's balanced meeting theorem on the ordinary clock. H2 concerns a
weight on the positive integers. The two incoming terms at y come from
the shortcut predecessors 2y and, when y is 2 modulo 3, (2y-1)/3.
Only positive net inflow away from 1 is charged. The scaled weights must
be approximable in mean by normalized profiles of odd period.

The boundary calculation is inspired by R. Banthia's work on fixed
thresholds, https://github.com/anotb/collatz-density-local/tree/main/Level/Descent.
It works here for arbitrary weights. The approximation and a partition
by powers of 2 and 3 give the coefficient log(4/3)/2 without assuming
that the terminating set has a natural density. The first-hit comparison
uses Cameron-Lyons' earlier argument in PR 124503.
-/

namespace OMA.R_OeisA153330_conjecture1_R3
open OeisA153330 Finset Filter Function
open scoped Topology
open Classical

/-- Most neighboring starts meet by the earliest possible first hit on either path. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (((range n).filter (fun i => ∃ k ≤ Nat.log 2 i,
    collatzStep^[k] i = collatzStep^[k] (i+1))).card : ℝ) / n) atTop (𝓝 1)

/-- A finite budget for net inflow away from 1, with weights normalized at infinity. -/
def H2 : Prop :=
  ∃ (v : ℕ → ℝ) (d : ℝ), 4*d < Real.log (4/3) ∧
    (∀ n : ℕ, ∑ i ∈ Icc 2 n, max 0
      (v (2*i) + (if i % 3 = 2 then v ((2*i-1)/3) else 0) - v i) ≤ d) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (g : ℕ → ℝ), Odd m ∧ Periodic g m ∧
      (∑ i ∈ range m, g i) = m ∧
      ∀ᶠ n : ℕ in atTop, ∑ i ∈ Icc 1 n, |(i : ℝ) * v i - g i| ≤ ε * n

theorem reach_step (x : ℕ) :
    (∃ k : ℕ, collatzStep^[k] (collatzStep x) = 1) ↔
      ∃ k : ℕ, collatzStep^[k] x = 1 := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+1,h⟩
  · rintro ⟨_ | k,h⟩
    · change x = 1 at h
      subst x
      exact ⟨2,rfl⟩
    · exact ⟨k,h⟩

theorem invariant {F : ℕ → ℝ}
    (hF : ∀ i, F i = if (∃ k : ℕ, collatzStep^[k] i = 1) then 0 else 1) :
    (∀ i, F (2*i) = F i) ∧ (∀ i, F (2*i+1) = F (3*i+2)) ∧ F 1 = 0 := by
  have inv (i : ℕ) : F (collatzStep i) = F i := by
    rw [hF,hF,reach_step]
  have even (i : ℕ) : F (2*i) = F i := by
    rw [← inv (2*i), show collatzStep (2*i) = i by unfold collatzStep; split <;> omega]
  refine ⟨even,fun i => ?_,by rw [hF,if_pos ⟨0,rfl⟩]⟩
  rw [← inv (2*i+1), show collatzStep (2*i+1) = 2*(3*i+2) by
    unfold collatzStep; split <;> omega,even]

theorem even_inputs (F v : ℕ → ℝ) (he : ∀ i, F (2*i) = F i) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, F i * v (2*i)) =
    ∑ i ∈ Ioc 0 (2*n) with i % 2 = 0, F i * v i := by
  refine sum_bij' (fun i _ => 2*i) (fun i _ => i/2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Ioc,mem_filter]; omega
  · simp only [mem_Ioc,mem_filter]; omega
  · intros; omega
  · simp only [mem_filter]; omega
  · intro i hi
    rw [he]

theorem odd_inputs (F v : ℕ → ℝ) (ho : ∀ i, F (2*i+1) = F (3*i+2)) (n : ℕ) :
    (∑ i ∈ Ioc 0 (6*n), F i * (if i % 3 = 2 then v ((2*i-1)/3) else 0)) =
    ∑ i ∈ Ioc 0 (4*n), F i * (if i % 2 = 1 then v i else 0) := by
  simp only [mul_ite,mul_zero]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun i _ => (2*i-1)/3) (fun i _ => (3*i+1)/2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Ioc,mem_filter]; omega
  · simp only [mem_Ioc,mem_filter]; omega
  · simp only [mem_Ioc,mem_filter]; omega
  · simp only [mem_Ioc,mem_filter]; omega
  · intro i hi
    simp only [mem_Ioc,mem_filter] at hi
    rw [show (2*i-1)/3 = 2*(i/3)+1 by omega,ho,show 3*(i/3)+2=i by omega]

/-- At height 6n the two crossing intervals have endpoints 3n, 4n and 6n. -/
theorem balance (F v : ℕ → ℝ) (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2)) (n : ℕ) :
    (∑ i ∈ Ioc 0 (6*n), F i *
      (v (2*i) + (if i % 3 = 2 then v ((2*i-1)/3) else 0) - v i)) =
      (∑ i ∈ Ioc (3*n) (6*n), F i * v (2*i)) -
      (∑ i ∈ Ioc (4*n) (6*n), F i * (if i % 2 = 1 then v i else 0)) := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [odd_inputs F v ho n, ← sum_Ioc_consecutive (fun i => F i * v (2*i))
    (Nat.zero_le (3*n)) (by omega : 3*n ≤ 6*n),even_inputs F v he,show 2*(3*n)=6*n by omega]
  have part := sum_filter_add_sum_filter_not (s := Ioc 0 (6*n))
    (p := fun i => i%2=0) (f := fun i => F i * v i)
  have cut := sum_Ioc_consecutive (fun i => F i * (if i%2=1 then v i else 0))
    (Nat.zero_le (4*n)) (by omega : 4*n ≤ 6*n)
  have eq : (∑ i ∈ Ioc 0 (6*n), F i * (if i%2=1 then v i else 0)) =
      ∑ i ∈ Ioc 0 (6*n) with ¬ i%2=0, F i * v i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | omega | simp
  rw [eq] at cut
  linarith only [part,cut]

theorem inflow {F v : ℕ → ℝ} {d : ℝ} (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2)) (h1 : F 1 = 0) (hF : ∀ i, F i ∈ Set.Icc (0:ℝ) 1)
    (hcost : ∀ n : ℕ, ∑ i ∈ Icc 2 n, max 0
      (v (2*i) + (if i % 3 = 2 then v ((2*i-1)/3) else 0) - v i) ≤ d)
    {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Ioc (3*n) (6*n), F i * v (2*i)) -
      (∑ i ∈ Ioc (4*n) (6*n), F i * (if i % 2 = 1 then v i else 0)) ≤ d := by
  rw [← balance F v he ho]
  let e (i : ℕ) := v (2*i) + (if i % 3 = 2 then v ((2*i-1)/3) else 0) - v i
  rw [← sum_Ioc_consecutive (fun i => F i * e i) (by decide : 0 ≤ (1:ℕ))
    (by omega : 1 ≤ 6*n),show Ioc (0:ℕ) 1 = {1} by decide,sum_singleton,h1,zero_mul,zero_add]
  rw [show Ioc 1 (6*n) = Icc 2 (6*n) by ext; simp only [mem_Icc,mem_Ioc]; omega]
  apply le_trans _ (hcost (6*n))
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 (e i)) (hF i).1).trans
    (mul_le_of_le_one_left (le_max_left 0 _) (hF i).2)

theorem bounded_sums {g : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    (hg : Periodic g m) (hs : (∑ i ∈ range m, g i) = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |∑ i ∈ range n, g i| ≤ B := by
  refine ⟨(∑ i ∈ range m, |g i|)+1, by positivity, ?_⟩
  let G (n : ℕ) := ∑ i ∈ range n, g i
  have hp : Periodic G m := by
    intro n
    unfold G
    rw [add_comm n m,sum_range_add,hs,zero_add]
    apply sum_congr rfl
    intro i hi
    rw [add_comm,hg i]
  intro n
  change |G n| ≤ _
  rw [← hp.map_mod_nat n]
  exact (abs_sum_le_sum_abs g _).trans ((sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.mod_lt n hm).le) (fun i _ _ => abs_nonneg (g i))).trans
      (le_add_of_nonneg_right (by norm_num)))

theorem profile_means {g : ℕ → ℝ} {m : ℕ} (hm : Odd m)
    (hg : Periodic g m) (hs : (∑ i ∈ range m, g i) = m) :
    (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |∑ i ∈ range n, (g (2*i)-1)| ≤ B) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      |∑ i ∈ range n, ((if i%2=1 then 2*g i else 0)-1)| ≤ B) := by
  obtain ⟨l,hl⟩ := hm
  have hm : 0 < m := by omega
  have dbl : Periodic g (2*m) := by simpa using hg.nat_mul 2
  constructor
  · apply bounded_sums hm
    · intro i
      simp only [mul_add,dbl (2*i)]
    have he : (∑ i ∈ range m, g (2*i)) =
        ∑ i ∈ range (2*m) with i%2=0, g i := by
      refine sum_bij' (fun i _ => 2*i) (fun j _ => j/2) ?_ ?_ ?_ ?_ ?_
      · simp only [mem_filter,mem_range]; omega
      · simp only [mem_filter,mem_range]; omega
      · intros; omega
      · simp only [mem_filter]; omega
      · intros; rfl
    rw [sum_sub_distrib,he,sum_filter,two_mul,sum_range_add,← sum_add_distrib]
    have h : (∑ i ∈ range m,
        ((if i % 2 = 0 then g i else 0) + (if (m+i) % 2 = 0 then g (m+i) else 0))) = m := by
      rw [← hs]
      apply sum_congr rfl
      intro i hi
      rw [add_comm m i,hg i]
      split_ifs <;> first | omega | simp
    rw [h,sum_const,card_range,nsmul_eq_mul,mul_one,sub_self]
  · apply bounded_sums (show 0 < 2*m by omega)
    · intro i
      simp only [dbl i,show (i+2*m)%2=i%2 by omega]
    rw [two_mul,sum_range_add,← sum_add_distrib]
    have eq : ∀ i, ((if i%2=1 then 2*g i else 0)-1) +
        ((if (m+i)%2=1 then 2*g (m+i) else 0)-1) = 2*g i - 2 := by
      intro i
      rw [add_comm m i,hg i]
      split_ifs <;> first | omega | ring
    simp_rw [eq]
    rw [sum_sub_distrib,← mul_sum,hs,sum_const,card_range,nsmul_eq_mul]
    ring

private theorem amp {i n : ℕ} (hn : 0 < n) (hi : n ≤ i) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |x / (2*i)| ≤ 1 / (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (div_nonneg hx.1 (by positivity))]
  exact div_le_div₀ (by norm_num) hx.2 hn' (by exact_mod_cast (show n ≤ 2*i by omega))

private theorem amp_step {i n : ℕ} (hn : 0 < n) (hi : n ≤ i) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |y / (2*((i+1:ℕ):ℝ)) - x / (2*i)| ≤ (|y-x| + 1 / (n:ℝ)) / n := by
  have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have le : (n:ℝ) ≤ i := by exact_mod_cast hi
  rw [Nat.cast_add_one,show y / (2*(i+1)) - x / (2*i) =
    (y-x) / (2*(i+1)) - (x/(2*i)) / (i+1) by field_simp; ring,add_div]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)*(i+1))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hn' (by linarith)
  · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < i+1)]
    exact div_le_div₀ (by positivity) (amp hn hi hx) hn' (by linarith)

theorem weighted_variation {F b : ℕ → ℝ} {n a : ℕ} {B : ℝ} (hn : 0 < n)
    (ha : n ≤ a) (hla : a < 6*n) (hF : ∀ i, F i ∈ Set.Icc (0:ℝ) 1)
    (hB : 0 < B) (hb : ∀ k, |∑ i ∈ range k, b i| ≤ B) :
    |∑ i ∈ Ioc a (6*n), (F i / (2*i)) * b i| ≤
      (8 + ∑ i ∈ range (6*n), |F (i+1) - F i|) / n * B := by
  let f (i : ℕ) := F i / (2*i)
  let p (i : ℕ) := ∑ j ∈ range i, b j
  have endpt (i : ℕ) (hi : n ≤ i) (j : ℕ) :
      |f i * p j| ≤ 1 / (n:ℝ) * B := by
    rw [abs_mul]
    exact mul_le_mul (amp hn hi (hF i)) (hb j) (abs_nonneg _) (by positivity)
  have r := sum_Ioc_by_parts f b hla
  simp only [smul_eq_mul] at r
  rw [r]
  have sub : Ioc a (6*n-1) ⊆ range (6*n) := by
    simp only [subset_iff,mem_Ioc,mem_range]
    omega
  have err : |∑ i ∈ Ioc a (6*n-1), (f (i+1) - f i) * p (i+1)| ≤
      (∑ i ∈ range (6*n), (|F (i+1) - F i| + 1 / (n:ℝ)) / n * B) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)))
    intro i hi
    rw [abs_mul]
    exact mul_le_mul (amp_step hn (by have := (mem_Ioc.mp hi).1; omega) (hF i))
      (hb (i+1)) (abs_nonneg _) (by positivity)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (endpt (6*n) (by omega) _) (endpt (a+1) (by omega) _)))
      err).trans ?_)
  rw [← sum_mul,← sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem compare_profile {F v h : ℕ → ℝ} {a n : ℕ} (hn : 0 < n)
    (ha : n ≤ a) (hla : a < 6*n) (hF : ∀ i, F i ∈ Set.Icc (0:ℝ) 1)
    {B : ℝ} (hB : 0 < B) (hb : ∀ k, |∑ i ∈ range k, (h i - 1)| ≤ B) :
    |(∑ i ∈ Ioc a (6*n), F i * v i) - (∑ i ∈ Ioc a (6*n), F i / (2*i))| ≤
      (∑ i ∈ Ioc a (6*n), |2*(i:ℝ)*v i - h i|) / n +
      (8 + ∑ i ∈ range (6*n), |F (i+1) - F i|) / n * B := by
  let e (i : ℕ) := 2*(i:ℝ)*v i - h i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have eq : (∑ i ∈ Ioc a (6*n), F i * v i) - (∑ i ∈ Ioc a (6*n), F i / (2*i)) =
      (∑ i ∈ Ioc a (6*n), F i / (2*i) * e i) +
      (∑ i ∈ Ioc a (6*n), F i / (2*i) * (h i-1)) := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by have := (mem_Ioc.mp hi).1; omega)
    dsimp [e]
    field_simp
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (weighted_variation hn ha hla hF hB hb))
  rw [sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hi' : (n:ℝ) ≤ 2*i := by
    have := (mem_Ioc.mp hi).1
    exact_mod_cast (show n ≤ 2*i by omega)
  rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*i),abs_of_nonneg (hF i).1]
  calc
    _ ≤ 1 / (n:ℝ) * |e i| :=
      mul_le_mul_of_nonneg_right (div_le_div₀ (by norm_num) (hF i).2 hn' hi') (abs_nonneg _)
    _ = _ := by unfold e; ring

theorem profile_errors {n : ℕ} (v g : ℕ → ℝ) :
    (∑ i ∈ Ioc (3*n) (6*n), |2*(i:ℝ)*v (2*i) - g (2*i)|) ≤
      ∑ i ∈ Icc 1 (12*n), |(i:ℝ)*v i - g i| ∧
    (∑ i ∈ Ioc (4*n) (6*n),
      |2*(i:ℝ)*(if i%2=1 then v i else 0) - (if i%2=1 then 2*g i else 0)|) ≤
      2 * ∑ i ∈ Icc 1 (12*n), |(i:ℝ)*v i - g i| := by
  let e (i : ℕ) := |(i:ℝ)*v i - g i|
  constructor
  · have sub : (Ioc (3*n) (6*n)).image (fun i => 2*i) ⊆ Icc 1 (12*n) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simp only [mem_Icc,mem_Ioc] at *
      omega
    refine le_trans (b := ∑ i ∈ (Ioc (3*n) (6*n)).image (fun i => 2*i), e i) ?_
      (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => abs_nonneg _))
    rw [sum_image (by intro i hi j hj h; dsimp at h; omega)]
    simp [e]
  · have sub : Ioc (4*n) (6*n) ⊆ Icc 1 (12*n) := by
      simp only [subset_iff,mem_Icc,mem_Ioc]
      omega
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (f := e) sub (fun i _ _ => abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold e
    split
    · rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    · simp only [mul_zero,sub_zero,abs_zero]
      positivity

/-- The unweighted harmonic mass on the interval left after cancellation. -/
theorem short_window {F v : ℕ → ℝ} {d : ℝ} (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2)) (h1 : F 1 = 0)
    (hF : ∀ i, F i ∈ Set.Icc (0:ℝ) 1)
    (hvar : Tendsto (fun n : ℕ => (8 + ∑ i ∈ range (6*n), |F (i+1)-F i|) / n) atTop (𝓝 0))
    (hcost : ∀ n : ℕ, ∑ i ∈ Icc 2 n, max 0
      (v (2*i) + (if i % 3 = 2 then v ((2*i-1)/3) else 0) - v i) ≤ d)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (g : ℕ → ℝ), Odd m ∧ Periodic g m ∧
      (∑ i ∈ range m, g i) = m ∧
      ∀ᶠ n : ℕ in atTop, ∑ i ∈ Icc 1 n, |(i : ℝ) * v i - g i| ≤ ε * n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ Ioc (3*n) (4*n), F i / (2*i)) ≤ d + δ := by
  obtain ⟨m,g,hm,hg,hs,h⟩ := happ (δ/72) (by positivity)
  obtain ⟨⟨B,hB,hb⟩, C,hC,hc⟩ := profile_means hm hg hs
  have vanish := hvar.mul_const (B+C)
  rw [zero_mul] at vanish
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    vanish.eventually (gt_mem_nhds (by positivity : 0 < δ/2))] with n hn hn' small
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have cost := inflow he ho h1 hF hcost hn'
  have eb := compare_profile (v := fun i => v (2*i)) (h := fun i => g (2*i)) hn'
    (by omega : n ≤ 3*n) (by omega) hF hB hb
  have ec := compare_profile (v := fun i => if i%2=1 then v i else 0)
    (h := fun i => if i%2=1 then 2*g i else 0) hn' (by omega : n ≤ 4*n) (by omega) hF hC hc
  obtain ⟨qb,qc⟩ := profile_errors (n := n) v g
  have e := hN (12*n) (by omega)
  have e1 := (div_le_div_of_nonneg_right (qb.trans e) hnR.le)
  have e2 := (div_le_div_of_nonneg_right (qc.trans
    (mul_le_mul_of_nonneg_left e (by norm_num))) hnR.le)
  rw [show δ/72 * ((12*n:ℕ):ℝ) / n = δ/6 by push_cast; field_simp; ring] at e1
  rw [show 2 * (δ/72 * ((12*n:ℕ):ℝ)) / n = δ/3 by push_cast; field_simp; ring] at e2
  have sub := sum_Ioc_consecutive (fun i => F i / (2*i))
    (by omega : 3*n ≤ 4*n) (by omega : 4*n ≤ 6*n)
  change (8 + ∑ i ∈ range (6*n), |F (i+1)-F i|) / n * (B+C) < δ/2 at small
  linarith only [cost,(abs_le.mp eb).1,(abs_le.mp ec).2,sub,small,e1,e2]

theorem scales_small {F A V : ℕ → ℝ} (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2))
    (hA : ∀ n : ℕ, A n = ∑ i ∈ Ioc 0 n, F i)
    (hV : ∀ n : ℕ, V n = ∑ i ∈ range n, |F (i+1)-F i|) (n : ℕ) :
    |A (2*n) - 2*A n| ≤ V (2*n) ∧ |A (3*n) - 3*A n| ≤ V (3*n) + 3*V (2*n) := by
  have asucc (m : ℕ) : A (m+1) = A m + F (m+1) := by
    rw [hA,hA,sum_Ioc_succ_top (by omega : 0 ≤ m)]
  have vsucc (m : ℕ) : V (m+1) = V m + |F (m+1) - F m| := by
    rw [hV,hV,sum_range_succ]
  induction n with
  | zero => simp [hA,hV]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,show 3*(n+1)=3*n+1+1+1 by omega]
    have eq : F (2*n+1+1) = F (n+1) := by simpa only [mul_add,mul_one,add_assoc] using he (n+1)
    have eq' : F (3*n+1+1) = F (2*n+1) := (ho n).symm
    rw [asucc (2*n+1),asucc (2*n),asucc n,asucc (3*n+1+1),asucc (3*n+1),asucc (3*n),
      vsucc (2*n+1),vsucc (2*n),vsucc (3*n+1+1),vsucc (3*n+1),vsucc (3*n)]
    have d := abs_le.mp (le_refl |F (2*n+1+1) - F (2*n+1)|)
    have e := abs_le.mp (le_refl |F (3*n+1+1) - F (3*n+1)|)
    have f := abs_le.mp (le_refl |F (3*n+1+1+1) - F (3*n+1+1)|)
    have p := abs_nonneg (F (2*n+1) - F (2*n))
    have q := abs_nonneg (F (3*n+1) - F (3*n))
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith only [eq,eq',abs_le.mp ih.1,abs_le.mp ih.2,d,e,f,p,q]

theorem scale_err {F A V : ℕ → ℝ} (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2))
    (hA : ∀ n : ℕ, A n = ∑ i ∈ Ioc 0 n, F i)
    (hV : ∀ n : ℕ, V n = ∑ i ∈ range n, |F (i+1)-F i|)
    {k : ℕ} (hk : ∃ a b : ℕ, k = 2^a*3^b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |A (k*n) - k*A n| ≤ B * V (k*n) := by
  have mono : Monotone V := by
    intro x y le
    rw [hV,hV]
    exact sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => abs_nonneg _)
  have extend (u v : ℕ) (hv : v = 2 ∨ v = 3)
      (ih : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |A (u*n) - u*A n| ≤ B * V (u*n)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |A ((v*u)*n) - (v*u:ℕ)*A n| ≤ B * V ((v*u)*n) := by
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨4+v*B,by positivity,fun n => ?_⟩
    rw [mul_assoc,Nat.cast_mul]
    have sm : |A (v*(u*n)) - v*A (u*n)| ≤ 4 * V (v*(u*n)) := by
      have hh := scales_small he ho hA hV (u*n)
      rcases hv with rfl|rfl <;> push_cast
      · linarith [abs_nonneg (A (2*(u*n)) - 2*A (u*n)),hh.1]
      · linarith [mono (show 2*(u*n) ≤ 3*(u*n) by omega),hh.2]
    have le := mul_le_mul_of_nonneg_left
      ((h n).trans (mul_le_mul_of_nonneg_left
        (mono (Nat.le_mul_of_pos_left (u*n) (by omega : 0 < v))) hB)) (Nat.cast_nonneg (α := ℝ) v)
    rw [show A (v*(u*n)) - (v:ℝ)*u*A n =
      (A (v*(u*n)) - v*A (u*n)) + v*(A (u*n)-u*A n) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ v by positivity)]
    linarith only [sm, le]
  obtain ⟨a,b,rfl⟩ := hk
  induction a with
  | zero =>
    rw [pow_zero,one_mul]
    induction b with
    | zero => exact ⟨0,le_rfl,fun _ => by simp⟩
    | succ b ih =>
      rw [pow_succ']
      exact extend _ _ (Or.inr rfl) ih
  | succ a ih =>
    rw [pow_succ',mul_assoc]
    exact extend _ _ (Or.inl rfl) ih

theorem scaled_prefix {F A : ℕ → ℝ} (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2))
    (hA : ∀ n : ℕ, A n = ∑ i ∈ Ioc 0 n, F i)
    (hvar : Tendsto (fun n : ℕ => (8 + ∑ i ∈ range (6*n), |F (i+1)-F i|) / n) atTop (𝓝 0))
    {k : ℕ} (hk : ∃ a b : ℕ, k = 2^a*3^b) :
    Tendsto (fun n : ℕ => |A (k*n) - k*A n| / n) atTop (𝓝 0) := by
  let V (n : ℕ) := ∑ i ∈ range n, |F (i+1) - F i|
  have pk : 0 < k := by obtain ⟨a,b,rfl⟩ := hk; positivity
  obtain ⟨B,hB,h⟩ := scale_err (V := V) he ho hA (fun _ => rfl) hk
  have grow : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ k*n from Nat.le_mul_of_pos_left n pk) tendsto_id
  have lim := (hvar.comp grow).const_mul (B*k)
  rw [mul_zero] at lim
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) lim
  have le : V (k*n) ≤ 8 + V (6*(k*n)) :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (show k*n ≤ 6*(k*n) by omega))
      (fun i _ _ => abs_nonneg (F (i+1)-F i))).trans (le_add_of_nonneg_left (by norm_num))
  apply le_trans (div_le_div_of_nonneg_right ((h n).trans (mul_le_mul_of_nonneg_left le hB))
    (by positivity : 0 ≤ (n:ℝ)))
  change _ ≤ B*k * ((8 + V (6*(k*n))) / ((k*n:ℕ):ℝ))
  rw [Nat.cast_mul]
  have pk' : (0:ℝ) < k := by positivity
  apply le_of_eq
  rw [div_mul_eq_div_div_swap]
  field_simp

lemma distinguish {i j k l : ℕ} (e : 2^i*3^k = 2^j*3^l) : k=l := by
  have f (a b : ℕ) : (2^a*3^b:ℕ).factorization 3 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),
      Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
    simp
  rw [← f i k,← f j l,e]

lemma close_scales (B : ℕ) (pB : 0 < B) :
    ∃ a b : ℕ, (∃ i j : ℕ, a = 2^i*3^j) ∧ (∃ i j : ℕ, b = 2^i*3^j) ∧ 0 < b ∧ b < a ∧ B*a ≤ (B+1)*b := by
  let L (i : ℕ) := Nat.log 2 (3^i)
  let c (i : ℕ) := B*3^i / 2^L i
  have bound (i : ℕ) : B ≤ c i ∧ c i < B*2 := by
    have low : 2^L i ≤ 3^i := Nat.pow_log_le_self _ (by positivity)
    have high : 3^i < 2^L i*2 := by simpa [L,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) (3^i)
    constructor
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_le_mul_left _ low)
    · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      exact (Nat.mul_lt_mul_of_pos_left high pB).trans_eq (by ring)
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range (B*2+1)) (t:=range (B*2)) (f:=c) (by simp) (fun n _ => mem_range.mpr (bound n).2)
  have ratio (u v : ℕ) (same : c u = c v) :
      B*(2^L v*3^u) ≤ (B+1)*(2^L u*3^v) := by
    have a : B*3^u < (c v+1)*2^L u := by
      rw [← same]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    have b : c v * 2^L v ≤ B*3^v := Nat.div_mul_le_self _ _
    have d : 2^L v ≤ 3^v := Nat.pow_log_le_self _ (by positivity)
    calc
      _ = 2^L v*(B*3^u) := by ring
      _ ≤ 2^L v*((c v+1)*2^L u) := Nat.mul_le_mul_left _ a.le
      _ = 2^L u * (c v * 2^L v + 2^L v) := by ring
      _ ≤ 2^L u * (B*3^v + 3^v) := Nat.mul_le_mul_left _ (Nat.add_le_add b d)
      _ = _ := by ring
  rcases lt_or_gt_of_ne (show 2^L j*3^i ≠ 2^L i*3^j from fun e => ne (distinguish e)) with h|h
  · exact ⟨_,_,⟨L i,j,rfl⟩,⟨L j,i,rfl⟩,by positivity,h,ratio j i eq.symm⟩
  · exact ⟨_,_,⟨L j,i,rfl⟩,⟨L i,j,rfl⟩,by positivity,h,ratio i j eq⟩



private theorem scale_mul {u v : ℕ} (hu : ∃ a b : ℕ, u = 2^a*3^b)
    (hv : ∃ a b : ℕ, v = 2^a*3^b) : ∃ a b : ℕ, u*v = 2^a*3^b := by
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hv
  exact ⟨a+c,b+d,by rw [pow_add,pow_add]; ring⟩

theorem tile (P : ℕ → ℕ → Prop) {B : ℕ} (pB : 0 < B)
    (join : ∀ a b c : ℕ, 0 < a → a ≤ b → b ≤ c → P a b → P b c → P a c)
    (small : ∀ a b : ℕ, (∃ i j : ℕ, a = 2^i*3^j) → (∃ i j : ℕ, b = 2^i*3^j) →
      0 < a → a ≤ b → B*b ≤ (B+1)*a → P a b) :
    ∃ c : ℕ, 0 < c ∧ P (3*c) (4*c) := by
  obtain ⟨r,s,hr,hs,ps,lt,close⟩ := close_scales B pB
  have work (t : ℕ) {a b : ℕ} (ha : ∃ i j : ℕ, a = 2^i*3^j)
      (hb : ∃ i j : ℕ, b = 2^i*3^j) (pa : 0 < a) (ab : a ≤ b) (ht : b*s^t ≤ a*r^t) :
      ∃ c : ℕ, (∃ i j : ℕ, c = 2^i*3^j) ∧ 0 < c ∧ P (a*c) (b*c) := by
    induction t generalizing a b with
    | zero =>
      simp only [pow_zero,mul_one] at ht
      refine ⟨1,⟨0,0,rfl⟩,by decide,?_⟩
      rw [mul_one,mul_one]
      exact small a b ha hb pa ab (by rw [show b=a by omega,add_mul]; omega)
    | succ t ih =>
      by_cases endpt : b*s ≤ a*r
      · refine ⟨1,⟨0,0,rfl⟩,by decide,?_⟩
        rw [mul_one,mul_one]
        apply small a b ha hb pa ab
        apply Nat.le_of_mul_le_mul_right _ ps
        nlinarith only [Nat.mul_le_mul_left B endpt,Nat.mul_le_mul_left a close]
      have hnext : b*s*s^t ≤ a*r*r^t := by
        simpa only [pow_succ',mul_assoc] using ht
      obtain ⟨c,hc,pc,step⟩ := ih (scale_mul ha hr) (scale_mul hb hs) (by nlinarith)
        (le_of_not_ge endpt) hnext
      refine ⟨s*c,scale_mul hs hc,by positivity,?_⟩
      rw [← mul_assoc,← mul_assoc]
      have ab' := Nat.mul_le_mul_right c (Nat.mul_le_mul_left a lt.le)
      apply join _ _ _ (by positivity) ab' (Nat.mul_le_mul_right c (le_of_not_ge endpt)) _ step
      apply small _ _ (scale_mul (scale_mul ha hs) hc) (scale_mul (scale_mul ha hr) hc)
        (by positivity) ab'
      simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (a*c) close
  have gt : 1 < (r:ℝ)/s := (one_lt_div (by positivity)).mpr (by exact_mod_cast lt)
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (4/3:ℝ) gt
  rw [div_pow,div_lt_div_iff₀ (by norm_num) (by positivity)] at ht
  have bound : 4*s^t ≤ 3*r^t := by
    rw [mul_comm _ (3:ℝ)] at ht
    exact_mod_cast ht.le
  obtain ⟨c,_,pc,h⟩ := work t (a := 3) (b := 4) ⟨0,1,rfl⟩ ⟨2,0,rfl⟩
    (by decide) (by decide) bound
  exact ⟨c,pc,h⟩

private theorem log_bound {a b B : ℕ} (_pB : 0 < B) (pa : 0 < a) (ab : a ≤ b)
    (close : B*b ≤ (B+1)*a) :
    (B:ℝ) * (Real.log b - Real.log a) ≤ (B+1) * ((b:ℝ)-a) / b := by
  have ha : (0:ℝ) < a := by positivity
  have hb : (0:ℝ) < b := by exact_mod_cast pa.trans_le ab
  have h : (B:ℝ)*b ≤ (B+1)*a := by exact_mod_cast close
  have ba : (0:ℝ) ≤ b - (a:ℝ) := sub_nonneg.mpr (by exact_mod_cast ab)
  rw [← Real.log_div hb.ne' ha.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by positivity : 0 < (b:ℝ)/a)) (Nat.cast_nonneg B)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h ba]

theorem harmonic_piece {F A : ℕ → ℝ} (hA : ∀ n : ℕ, A n = ∑ i ∈ Ioc 0 n, F i)
    (hF : ∀ i, 0 ≤ F i)
    {B a b : ℕ} (pB : 0 < B) (pa : 0 < a) (ab : a ≤ b)
    (close : B*b ≤ (B+1)*a)
    (ha : Tendsto (fun n : ℕ => |A (a*n) - a*A n| / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => |A (b*n) - b*A n| / n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (B:ℝ) * (Real.log b - Real.log a) * (A n / n) ≤
      2 * (B+1) * (∑ i ∈ Ioc (a*n) (b*n), F i / (2*i)) + ε := by
  have tend := (ha.add hb).const_mul (((B:ℝ)+1)/b)
  rw [add_zero,mul_zero] at tend
  filter_upwards [tend.eventually_lt_const hε,eventually_gt_atTop 0] with n small hn
  have hb' : (0:ℝ) < b := by exact_mod_cast pa.trans_le ab
  have hn' : (0:ℝ) < n := by positivity
  have hsum : (A (b*n) - A (a*n)) / ((b:ℝ)*n) ≤
      2 * ∑ i ∈ Ioc (a*n) (b*n), F i / (2*i) := by
    rw [hA,hA,← sum_Ioc_consecutive F (Nat.zero_le (a*n)) (Nat.mul_le_mul_right n ab),
      add_sub_cancel_left,sum_div,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hl := (mem_Ioc.mp hi).1
    have hu := (mem_Ioc.mp hi).2
    have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    rw [show 2 * (F i / (2*i)) = F i / i by ring]
    exact div_le_div_of_nonneg_left (hF i) hp (by exact_mod_cast hu)
  have nonneg : 0 ≤ A n := by rw [hA]; exact sum_nonneg (fun i _ => hF i)
  apply (mul_le_mul_of_nonneg_right (log_bound pB pa ab close)
    (div_nonneg nonneg hn'.le)).trans
  have upper := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ B+1)
  have cost : ((b:ℝ)-a) * A n ≤ A (b*n) - A (a*n) +
      (|A (a*n) - a*A n| + |A (b*n) - b*A n|) := by
    linarith only [le_abs_self (A (a*n) - a*A n),neg_le_abs (A (b*n) - b*A n)]
  have price := mul_le_mul_of_nonneg_left cost (by positivity : (0:ℝ) ≤
    ((B:ℝ)+1) / (b*n))
  rw [mul_add] at price
  have err : ((B:ℝ)+1) / (b*n) * (|A (a*n) - a*A n| + |A (b*n) - b*A n|) ≤ ε := by
    apply le_trans _ small.le
    apply le_of_eq
    ring
  rw [show ((B:ℝ)+1) * ((b:ℝ)-a) / b * (A n / n) =
    ((B:ℝ)+1) / (b*n) * (((b:ℝ)-a)*A n) by ring]
  refine price.trans (add_le_add ?_ err)
  rw [div_mul_eq_mul_div,mul_comm 2, mul_assoc]
  rw [← mul_div_assoc] at upper
  exact upper

theorem rescale_window {F A : ℕ → ℝ} (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2))
    (hF : ∀ i, 0 ≤ F i)
    (hA : ∀ n : ℕ, A n = ∑ i ∈ Ioc 0 n, F i)
    (hvar : Tendsto (fun n : ℕ => (8 + ∑ i ∈ range (6*n), |F (i+1)-F i|) / n) atTop (𝓝 0))
    {B : ℕ} (pB : 0 < B) :
    ∃ c : ℕ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (B:ℝ) * Real.log (4/3) * (A n / n) ≤
      2 * (B+1) * (∑ i ∈ Ioc (3*(c*n)) (4*(c*n)), F i / (2*i)) + ε := by
  let P (a b : ℕ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (B:ℝ) * (Real.log b - Real.log a) * (A n / n) ≤
      2 * (B+1) * (∑ i ∈ Ioc (a*n) (b*n), F i / (2*i)) + ε
  have join : ∀ a b c, 0 < a → a ≤ b → b ≤ c → P a b → P b c → P a c := by
    intro a b c _ ab bc u v ε hε
    filter_upwards [u (ε/2) (by positivity),v (ε/2) (by positivity)] with n hu hv
    rw [← sum_Ioc_consecutive _ (Nat.mul_le_mul_right n ab) (Nat.mul_le_mul_right n bc)]
    linarith only [hu,hv]
  obtain ⟨c,hc,many⟩ := tile P pB join (fun _ _ ha hb pa ab cl ε pe =>
    harmonic_piece hA hF pB pa ab cl (scaled_prefix he ho hA hvar ha)
      (scaled_prefix he ho hA hvar hb) pe)
  refine ⟨c,hc,fun ε pe => ?_⟩
  have logs : Real.log ((4*c:ℕ):ℝ) - Real.log ((3*c:ℕ):ℝ) = Real.log (4/3) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_div (by norm_num) (by norm_num)]
    ring
  simpa only [logs,Nat.mul_assoc] using many ε pe

/-- A bound for the net current gives a bound for ordinary prefix proportions. -/
theorem sharp {F : ℕ → ℝ} (he : ∀ i, F (2*i) = F i)
    (ho : ∀ i, F (2*i+1) = F (3*i+2)) (hF : ∀ i, 0 ≤ F i)
    (hvar : Tendsto (fun n : ℕ => (8 + ∑ i ∈ range (6*n), |F (i+1)-F i|) / n) atTop (𝓝 0))
    {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Ioc (3*n) (4*n), F i / (2*i)) ≤ d + δ)
    {r : ℝ} (hr : 2*d < r * Real.log (4/3)) :
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ Ioc 0 n, F i) ≤ r * n := by
  obtain ⟨B,hB⟩ := exists_nat_gt (2*d/(r * Real.log (4/3) - 2*d))
  have p : 0 < r * Real.log (4/3) - 2*d := by linarith
  have pB : 0 < B := by exact_mod_cast (show (0:ℝ) < B from (by positivity : 0 ≤
    2*d/(r * Real.log (4/3) - 2*d)).trans_lt hB)
  rw [div_lt_iff₀ p] at hB
  let δ := ((B:ℝ) * (r * Real.log (4/3) - 2*d) - 2*d) / (2*B + 3)
  have pd : 0 < δ := div_pos (sub_pos.mpr hB) (by positivity)
  have room : 2*((B:ℝ)+1)*(d+δ)+δ = B * Real.log (4/3) * r := by
    unfold δ
    field_simp
    ring
  obtain ⟨c,hc,h⟩ := rescale_window (A := fun n => ∑ i ∈ Ioc 0 n, F i)
    he ho hF (fun _ => rfl) hvar pB
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw δ pd)
  filter_upwards [h δ pd,eventually_ge_atTop N, eventually_gt_atTop 0] with n hh hn hn'
  have bound := hN (c*n) (hn.trans (Nat.le_mul_of_pos_left _ hc))
  have L := Real.log_pos (by norm_num : (1:ℝ) < 4/3)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < B * Real.log (4/3))
  exact hh.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 2*(B+1))) δ).trans_eq room)

theorem reach_iterate (i k : ℕ) :
    (∃ j : ℕ, collatzStep^[j] (collatzStep^[k] i) = 1) ↔ ∃ j : ℕ, collatzStep^[j] i = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',reach_step,ih]

theorem miss_limit {M : ℕ → Prop} [DecidablePred M]
    (h : Tendsto (fun n : ℕ => (((range n).filter M).card : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (((range n).filter (fun i => ¬ M i)).card : ℝ) / n)
      atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [sub_self] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have eq := card_filter_add_card_filter_not (s:=range n) (p:=M)
  rw [card_range] at eq
  have e : (((range n).filter M).card:ℝ)+
      (((range n).filter (fun i => ¬ M i)).card:ℝ)=n := by exact_mod_cast eq
  have hp : (n:ℝ) ≠ 0 := by positivity
  field_simp
  linarith

theorem changes {F : ℕ → ℝ} {M : ℕ → Prop} [DecidablePred M]
    (hF : ∀ i, F i ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, M i → F (i+1) = F i)
    (miss : Tendsto (fun n : ℕ => (((range n).filter (fun i => ¬ M i)).card : ℝ) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (8 + ∑ i ∈ range (6*n), |F (i+1)-F i|) / n) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 6*n by omega) tendsto_id
  have b := (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).add
    ((miss.comp grow).const_mul 6)
  rw [mul_zero,add_zero] at b
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) b
  have sum : (∑ i ∈ range (6*n), |F (i+1) - F i|) ≤
      (((range (6*n)).filter (fun i => ¬ M i)).card:ℝ) := by
    rw [← sum_boole]
    refine sum_le_sum fun i _ => ?_
    by_cases h : M i
    · simp [h,hm i h]
    · simp only [if_pos h]
      rw [abs_le]
      have h0 := hF i
      have h1 := hF (i+1)
      constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
  dsimp only [comp_apply]
  rw [add_div]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right sum (by positivity : 0 ≤ (n:ℝ))).trans_eq ?_)
  push_cast
  ring

private theorem back_bound (n x : ℕ) : x ≤ 2^n * collatzStep^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : x ≤ 2 * collatzStep x := by unfold collatzStep; split <;> omega
    rw [iterate_succ_apply,pow_succ',Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left 2 (ih _))

/-- The synchronized first-hit comparison of @Cameron-Lyons, PR 124503. -/
theorem match_before_one {i : ℕ} (hi : 0 < i)
    (meet : ∃ k ≤ Nat.log 2 i, collatzStep^[k] i = collatzStep^[k] (i+1))
    (hit : ∃ k : ℕ, collatzStep^[k] i = 1) : a i = some 0 := by
  obtain ⟨k,hk,hmeet⟩ := meet
  have eq : {j : ℕ | collatzStep^[j] (i+1) = 1} = {j : ℕ | collatzStep^[j] i = 1} := by
    ext j
    simp only [Set.mem_ofPred_eq]
    by_cases hj : j < k
    · have h : 2^j < i := calc
        2^j < 2^k := Nat.pow_lt_pow_right (by decide) hj
        _ ≤ 2^(Nat.log 2 i) := Nat.pow_le_pow_right (by decide) hk
        _ ≤ i := Nat.pow_log_le_self _ (by omega)
      constructor <;> intro ha
      · have hb := back_bound j (i+1)
        rw [ha,mul_one] at hb
        omega
      · have hb := back_bound j i
        rw [ha,mul_one] at hb
        omega
    rw [show j = (j-k)+k by omega,iterate_add_apply,iterate_add_apply,hmeet]
  have next : ∃ j : ℕ, collatzStep^[j] (i+1) = 1 := by
    obtain ⟨j,hj⟩ := hit
    exact ⟨j,(Set.ext_iff.mp eq j).mpr hj⟩
  rw [a,if_neg (by omega),collatzSteps,collatzSteps,if_neg (by omega),if_pos next,
    if_neg (by omega),if_pos hit,eq]
  simp

theorem cover {F : ℕ → ℝ} (hF : ∀ i, F i = if (∃ k : ℕ, collatzStep^[k] i = 1) then 0 else 1)
    {M : ℕ → Prop} [DecidablePred M]
    (hs : ∀ i, M i → ∃ k ≤ Nat.log 2 i, collatzStep^[k] i = collatzStep^[k] (i+1))
    (n : ℕ) :
    (n : ℝ) ≤ (((Icc 1 n).filter (fun i => a i = some 0)).card : ℝ) +
      (∑ i ∈ Ioc 0 n, F i) + ((((range n).filter (fun i => ¬ M i)).card:ℝ) + 1) := by
  let Z := (Icc 1 n).filter fun i => a i = some 0
  let B := (Icc 1 n).filter fun i => ¬ ∃ k : ℕ, collatzStep^[k] i = 1
  let E := (range n).filter fun i => ¬ M i
  have eq : (∑ i ∈ Ioc 0 n, F i) = (B.card:ℝ) := by
    unfold B
    rw [← sum_boole,show Ioc 0 n = Icc 1 n by ext; simp only [mem_Icc,mem_Ioc]; omega]
    refine sum_congr rfl fun i _ => ?_
    rw [hF]
    split_ifs <;> rfl
  have sub : Icc 1 n ⊆ Z ∪ B ∪ insert n E := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases hit : ∃ k : ℕ, collatzStep^[k] i = 1
    · by_cases hm : M i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨hi,match_before_one hl (hs i hm) hit⟩))
      apply mem_union_right
      by_cases last : i = n
      · exact last ▸ mem_insert_self _ _
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hit⟩))
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_insert_le _ _)))
  rw [Nat.card_Icc] at h
  simp only [Nat.add_sub_cancel] at h
  rw [eq]
  exact_mod_cast h

theorem majority {F : ℕ → ℝ} {M : ℕ → Prop} [DecidablePred M]
    (hF : ∀ i, F i = if (∃ k : ℕ, collatzStep^[k] i = 1) then 0 else 1)
    (hs : ∀ i, M i → ∃ k ≤ Nat.log 2 i, collatzStep^[k] i = collatzStep^[k] (i+1))
    (miss : Tendsto (fun n : ℕ => (((range n).filter (fun i => ¬ M i)).card : ℝ) / n)
      atTop (𝓝 0)) {r : ℝ} (hr : r < 1 / 2)
    (hb : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Ioc 0 n, F i) ≤ r * n) :
    type_of% @OeisA153330.conjecture1 := by
  let Z (n : ℕ) := ((Icc 1 n).filter fun i => a i = some 0).card
  change 1/2 < atTop.liminf (fun n : ℕ => (Z n : ℝ) / n)
  have up (n : ℕ) : (Z n : ℝ) / n ≤ 1 := by
    by_cases hn : n=0
    · simp [hn]
    apply (div_le_one (by positivity)).mpr
    have le : Z n ≤ n := by
      unfold Z
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    exact_mod_cast le
  obtain ⟨u,hu,hu'⟩ := exists_between (by linarith : 1/2 < 1-r)
  apply hu.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop up) ?_)
  have t := miss.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [add_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually_lt_const
    (by linarith : 0 < 1-r-u), hb] with n hn he hb'
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← add_div,div_lt_iff₀ hp] at he
  rw [le_div_iff₀ hp]
  unfold Z
  linarith only [cover hF hs n,he,hb']

theorem main : H1 → H2 → type_of% @OeisA153330.conjecture1 := by
  intro meet cert
  let F (i : ℕ) : ℝ := if (∃ k : ℕ, collatzStep^[k] i = 1) then 0 else 1
  let M (i : ℕ) := ∃ k ≤ Nat.log 2 i, collatzStep^[k] i = collatzStep^[k] (i+1)
  have miss := miss_limit (M := M) meet
  have hF : ∀ i, F i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    unfold F
    split <;> simp
  have hm : ∀ i, M i → F (i+1) = F i := by
    rintro i ⟨k,_,eq⟩
    unfold F
    rw [← reach_iterate (i+1) k,← reach_iterate i k,eq]
  obtain ⟨he,ho,h1⟩ := invariant (F := F) (fun _ => rfl)
  have var := changes hF hm miss
  obtain ⟨v,d,hd,cost,approx⟩ := cert
  have hd0 := cost 0
  simp at hd0
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 4/3)
  obtain ⟨r,hlo,hhi⟩ := exists_between (show 2*d / Real.log (4/3) < 1/2 by
    rw [div_lt_iff₀ pos]; linarith)
  have bound := sharp he ho (fun i => (hF i).1) var hd0
    (fun _ hδ => short_window he ho h1 hF var cost approx hδ) ((div_lt_iff₀ pos).mp hlo)
  exact majority (fun _ => rfl) (fun _ h => h) miss hhi bound

end OMA.R_OeisA153330_conjecture1_R3
