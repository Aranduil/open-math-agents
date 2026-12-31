import OMAStatements.S_oeis_a257338
import Mathlib

/-!
# Recovering joint prime supports from marginal counts

Source: https://oeis.org/A257338
Downward translations in R1.H1 can be restricted to any class preserved
by the stride. Furthermore one can use any residue at stages with no
earlier neighbour divisible by the prime. Together these give a positive
density of even labels and a lower bound for each joint count, with
errors depending only on the shortfalls of individual odd-prime counts.
-/
open Finset OMA.S_oeis_a257338
open scoped Classical
namespace OMA.R_oeis_a257338_R2
/-- The aggregate reciprocal weight of sufficiently large odd primes on
earlier neighbours is small. The number of factors has subquadratic total.
These estimates can be obtained from the moment bounds used for R1.H1. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
    ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    let w := fun n => ∏ i ∈ (range n).filter
      (fun i => 4 ≤ n ∧ Adjacent (position i) (position n)), a i
    let P := fun n => ((Ioc 2 (w n)).filter Nat.Prime).filter (· ∣ w n)
    (∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ K ≥ B, ∀ n : ℕ,
      ∑ j ∈ range n, ∑ p ∈ (P j).filter (K < ·), 1 / ((p-1:ℕ):ℝ) ≤ ε * ((n:ℝ)+36)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ,
      ∑ j ∈ range n, ((P j).card : ℝ) ≤ (n:ℝ)*(ε*n+R)) ∧
    (∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) → ∀ n : ℕ,
      ∑ i ∈ range n, ∑ j ∈ (range i).filter
        (fun j => 4 ≤ i ∧ Adjacent (position j) (position i)), f j ≤ 4 * ∑ j ∈ range n, f j)

/-- For every finite cutoff, take arbitrarily long common prefixes on
which each individual odd prime's count reaches its expected share up to
any prescribed relative error. No joint divisibilities are assumed. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
    ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ n > R, ∀ q : ℕ, q.Prime → 2 < q → q ≤ B →
      (n:ℝ) ≤ q * (((range n).filter fun i => q ∣ a i).card : ℝ) + ε*n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c46f86356b7c1c6edc906c794639a95d9c6bd1a3/reductions/oeis-a257338.R1.lean (via LTS Wiki)
-- Source: OEIS A257338 and the registered four-arm model from upstream PR #84885.
-- Credit: @sturdy4days
/-- Eligibility depends only on labels strictly before the current stage. -/
theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j) :
    Eligible a n v ↔ Eligible b n v := by
  unfold Eligible
  constructor <;> rintro ⟨gt, fresh, cop⟩ <;> refine ⟨gt, ?_, ?_⟩
  · intro j hj
    simpa only [← h j hj] using fresh j hj
  · intro j hj adj
    simpa only [← h j hj] using cop j hj adj
  · intro j hj
    simpa only [h j hj] using fresh j hj
  · intro j hj adj
    simpa only [h j hj] using cop j hj adj

/-- A prime above every preceding positive label is an eligible choice. -/
theorem exists_prime_eligible (a : ℕ → ℕ) (n : ℕ) (ha : ∀ j < n, 0 < a j) :
    ∃ p, Nat.Prime p ∧ Eligible a n p := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sup a + 1)
  have lt (j : ℕ) (hj : j < n) : a j < p :=
    lt_of_le_of_lt (Finset.le_sup (f := a) (Finset.mem_range.mpr hj)) (by omega)
  exact ⟨p, hp, hp.one_lt, fun j hj => (lt j hj).ne, fun j hj _ =>
    hp.coprime_iff_not_dvd.mpr fun hd => (lt j hj).not_ge (Nat.le_of_dvd (ha j hj) hd)⟩

theorem exists_raw : ∃ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) := by
  classical
  let Label := {v : ℕ // 1 < v}
  let pre (n : ℕ) (f : ∀ j, j < n → Label) (j : ℕ) : ℕ :=
    if h : j < n then (f j h).val else 2
  have canExtend (n : ℕ) (f : ∀ j, j < n → Label) : ∃ v, Eligible (pre n f) n v := by
    have hp (j : ℕ) (hj : j < n) : 0 < pre n f j := by
      simpa only [pre, dif_pos hj] using Nat.zero_lt_of_lt (f j hj).property
    obtain ⟨p, _, h⟩ := exists_prime_eligible _ _ hp
    exact ⟨p, h⟩
  let step (n : ℕ) (f : ∀ j, j < n → Label) : Label :=
    if n < 4 then ⟨n + 2, by omega⟩ else
      ⟨Nat.find (canExtend n f), (Nat.find_spec (canExtend n f)).1⟩
  let label (n : ℕ) : Label := Nat.strongRecOn n step
  have eqn (n : ℕ) : label n = step n (fun j _ => label j) := Nat.strongRecOn_eq step n
  let a (n : ℕ) := (label n).val
  have seed (n : ℕ) (h : n < 4) : a n = n + 2 := by
    change (label n).val = n + 2
    rw [eqn, show step n (fun j _ => label j) = ⟨n+2, by omega⟩ from if_pos h]
  refine ⟨a, seed 0 (by decide), seed 1 (by decide), seed 2 (by decide),
    seed 3 (by decide), ?_⟩
  intro n h
  let f (j : ℕ) (_ : j < n) := label j
  have same (j : ℕ) (hj : j < n) : pre n f j = a j := by
    simp only [pre, dif_pos hj, f, a]
  have value : a n = Nat.find (canExtend n f) := by
    change (label n).val = _
    rw [eqn]
    exact congrArg Subtype.val (show step n f =
      ⟨Nat.find (canExtend n f), (Nat.find_spec (canExtend n f)).1⟩ from if_neg (by omega))
  rw [value]
  refine ⟨(eligible_congr same).mp (Nat.find_spec _), ?_⟩
  intro v hv
  exact Nat.find_min' _ ((eligible_congr same).mpr hv)

theorem raw_seed {a : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))) {n : ℕ} (hn : n < 4) : a n = n + 2 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := ha
  interval_cases n <;> simp only [h0, h1, h2, h3]

theorem raw_one_lt {a : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))) (n : ℕ) : 1 < a n := by
  by_cases h : n < 4
  · rw [raw_seed ha h]
    omega
  · exact (ha.2.2.2.2 n (by omega)).1.1

theorem raw_injective {a : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))) : Function.Injective a := by
  have fresh {j n : ℕ} (h : j < n) : a j ≠ a n := by
    by_cases hs : n < 4
    · rw [raw_seed ha (h.trans hs), raw_seed ha hs]
      omega
    · exact (ha.2.2.2.2 n (by omega)).1.2.1 j h
  intro j n heq
  rcases lt_trichotomy j n with hj | he | hn
  · exact ((fresh hj) heq).elim
  · exact he
  · exact ((fresh hn) heq.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c46f86356b7c1c6edc906c794639a95d9c6bd1a3/proofs/oeis-a257338.R1.H1.lean (via LTS Wiki)
-- Credit: @yxchen-leo
-- Source: https://oeis.org/A257338
-- Source: https://lefttosolve.com/p/oeis-a257338.R1.H1/agent.txt
theorem coprime_prod (q : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Coprime q p) :
    Nat.Coprime q (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul_right
      (ih fun p hp => h p (mem_insert_of_mem hp))


theorem choose_stride {q m K : ℕ} (hq : q.Prime) (hm : 0 < m)
    (cop : Nat.Coprime q m) (hk : m ≤ K) :
    ∃ U, 0 < U ∧ m ∣ U ∧ Nat.Coprime q U ∧
      (∀ p : ℕ, p.Prime → p ≤ K → p ≠ q → p ∣ U) ∧
      (∀ p : ℕ, p.Prime → K < p → Nat.Coprime p U) := by
  let V := (Ioc 0 K).filter fun p => p.Prime ∧ p ≠ q
  refine ⟨m * ∏ p ∈ V, p, Nat.mul_pos hm ?_, dvd_mul_right _ _, cop.mul_right ?_, ?_, ?_⟩
  · exact prod_pos fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1
  · apply coprime_prod
    intro p hp
    obtain ⟨_,p',ne⟩ := mem_filter.mp hp
    exact hq.coprime_iff_not_dvd.mpr fun he =>
      ne (((Nat.dvd_prime p').mp he).resolve_left hq.ne_one).symm
  · intro p hp le ne
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem id (s := V) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,le⟩,hp,ne⟩)) _
  · intro p hp lt
    refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr ?_) ?_
    · exact fun h => (Nat.le_of_dvd hm h).not_gt (hk.trans_lt lt)
    apply coprime_prod
    intro i hi
    obtain ⟨e,_⟩ := mem_filter.mp hi
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      (not_lt_of_ge ((Nat.le_of_dvd (mem_Ioc.mp e).1 h).trans (mem_Ioc.mp e).2)) lt

theorem chunks {S : Finset ℕ} {p D : ℕ} (hp : 0 < p)
    (hi : ∀ i ∈ S, i < D*p)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → p ∣ j-i) : S.card ≤ D := by
  have sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i / p ≠ j / p := by
    intro i ei j ej lt eq
    have diff := Nat.le_of_dvd (by omega : 0 < j-i) (h i ei j ej lt.le)
    have a := Nat.div_mul_le_self i p
    have b := Nat.lt_mul_div_succ j hp
    rw [← eq, mul_add, mul_one, mul_comm p] at b
    omega
  have sub : S.image (· / p) ⊆ range D := by
    intro x hx
    obtain ⟨i,ei,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (hi i ei))
  have inj : Set.InjOn (· / p) (S : Set ℕ) := by
    intro i ei j ej eq
    rcases lt_trichotomy i j with e|e|e
    · exact (sep i ei j ej e eq).elim
    · exact e
    exact (sep j ej i ei e eq.symm).elim
  simpa only [card_image_of_injOn inj,card_range] using card_le_card sub

theorem reject_count {p U v M : ℕ} (hp : p.Prime) (cop : Nat.Coprime p U)
    (hv : U*M ≤ v) :
    ((range M).filter fun k => p ∣ v - U*(k+1)).card ≤ M/p+1 := by
  apply chunks hp.pos
  · intro k hk
    have e := Nat.lt_mul_div_succ M hp.pos
    rw [mul_comm] at e
    exact (mem_range.mp (mem_filter.mp hk).1).trans e
  intro i hi j hj ij
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have step := Nat.mul_le_mul_left U (show j+1 ≤ M from hj')
  have eq : v - U*(i+1) - (v - U*(j+1)) = U*(j-i) := by
    rw [Nat.mul_sub]
    simp only [mul_add,mul_one] at step ⊢
    have := Nat.mul_le_mul_left U ij
    omega
  apply cop.dvd_of_dvd_mul_left
  rw [← eq]
  exact Nat.dvd_sub (mem_filter.mp hi).2 (mem_filter.mp hj).2


theorem offset_upper {q t U : ℕ} (hq : q.Prime) (cop : Nat.Coprime q U)
    (X Y : Finset ℕ) (D : ℕ) (hx : ∀ v ∈ X, q ∣ v+t) :
    ∑ v ∈ X, ((range (D*q)).filter fun k => U*(k+1) ≤ v ∧ v-U*(k+1) ∈ Y).card ≤ Y.card*D := by
  let land := fun v => (range (D*q)).filter fun k => U*(k+1) ≤ v ∧ v-U*(k+1) ∈ Y
  let offsets := fun y => (range (D*q)).filter fun k => q ∣ y + U*(k+1)+t
  have offset_count (y : ℕ) : (offsets y).card ≤ D := by
    refine chunks hq.pos (fun k hk => mem_range.mp (mem_filter.mp hk).1) ?_
    intro i hi j hj ij
    have eq : y+U*(j+1)+t-(y+U*(i+1)+t) = U*(j-i) := by
      rw [Nat.mul_sub]
      simp only [mul_add,mul_one]
      omega
    apply cop.dvd_of_dvd_mul_left
    rw [← eq]
    exact Nat.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have k : (X.sigma land).card ≤
      (Y.sigma fun y => offsets y).card := by
    apply card_le_card_of_injOn (fun w => ⟨w.1-U*(w.2+1), w.2⟩)
    · rintro ⟨v,k⟩ hv
      obtain ⟨a,b⟩ := mem_sigma.mp hv
      change k ∈ land v at b
      obtain ⟨m,c,f⟩ := mem_filter.mp b
      exact mem_sigma.mpr ⟨f,mem_filter.mpr ⟨m,by
        change q ∣ v - U*(k+1) + U*(k+1)+t
        rw [Nat.sub_add_cancel c]
        exact hx _ a⟩⟩
    · rintro ⟨v,i⟩ x ⟨w,j⟩ y eq
      have a : U*(i+1) ≤ v := (mem_filter.mp (mem_sigma.mp x).2).2.1
      have b : U*(j+1) ≤ w := (mem_filter.mp (mem_sigma.mp y).2).2.1
      have e : i = j := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) eq
      have u : v - U*(i+1) = w - U*(j+1) := congrArg Sigma.fst eq
      subst j
      have : v = w := by omega
      subst w
      rfl
  rw [card_sigma,card_sigma] at k
  exact k.trans ((sum_le_card_nsmul _ _ D (fun y _ => offset_count y)).trans
    (by simp))

theorem by_price {U K M v : ℕ}
    (clear : ∀ p : ℕ, p.Prime → K < p → Nat.Coprime p U)
    (P : Finset ℕ) (good : ∀ p ∈ P, 2 < p ∧ p.Prime) (big : U*M ≤ v) :
    (((P.filter (K < ·)).biUnion fun p => (range M).filter fun k =>
      p ∣ v-U*(k+1)).card : ℝ) ≤
      M * (∑ p ∈ P.filter (K < ·), 1 / ((p-1:ℕ):ℝ)) + P.card := by
  let S := P.filter (K < ·)
  let A := fun p => (range M).filter fun k => p ∣ v-U*(k+1)
  have h : ((S.biUnion A).card : ℝ) ≤ ∑ p ∈ S, ((A p).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (S.biUnion A).card ≤ ∑ p ∈ S, (A p).card)
  refine h.trans ?_
  calc
    _ ≤ ∑ p ∈ S, ((M:ℝ) * (1 / ((p-1:ℕ):ℝ)) + 1) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hf,gt⟩ := mem_filter.mp hp
      obtain ⟨ho,pr⟩ := good p hf
      have l : ((A p).card:ℝ) ≤ ((M / p:ℕ) : ℝ)+1 := by
        exact_mod_cast reject_count pr (clear p pr gt) big
      have k : ((M / p:ℕ) : ℝ) ≤ (M:ℝ)/p := by
        apply (le_div_iff₀ (by exact_mod_cast pr.pos : 0 < (p:ℝ))).mpr
        exact_mod_cast Nat.div_mul_le_self M p
      refine l.trans (add_le_add_left ?_ _)
      refine k.trans ?_
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
        (by exact_mod_cast (show 0 < p-1 by omega)) (by gcongr; omega)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl (by exact_mod_cast (show S.card ≤ P.card from card_filter_le _ _))

set_option maxHeartbeats 600000 in
theorem one_shift {q U K M j n : ℕ} {a : ℕ → ℕ} {C : ℕ → Prop}
    (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (P : Finset ℕ) (good : ∀ p ∈ P, 2 < p ∧ p.Prime)
    (captures : 4 ≤ j → ∀ i < j, Adjacent (position i) (position j) →
      ∀ p : ℕ, 2 < p → p.Prime → p ∣ a i → p ∈ P)
    (u : 0 < U) (stay : ∀ v k : ℕ, C (v+U*(k+1)) → C v) (k2 : 2 ≤ K)
    (use : ∀ p : ℕ, p.Prime → p ≤ K → p ≠ q → p ∣ U)
    (clear : ∀ p : ℕ, p.Prime → K < p → Nat.Coprime p U)
    (hj : j < n) (cj : C (a j))
    (dq : 4 ≤ j → ∀ i < j, Adjacent (position i) (position j) → ¬ q ∣ a i) :
    let Y := ((range n).filter fun i => C (a i)).image a
    (M : ℝ) ≤ ((range M).filter fun k => U*(k+1) ≤ a j ∧ a j-U*(k+1) ∈ Y).card +
      (M:ℝ)*(∑ p ∈ P.filter (K < ·), 1 / ((p-1:ℕ):ℝ)) + P.card +
      (M:ℝ)*(if a j ≤ U*M+5 then 1 else 0) := by
  intro Y
  let A := (range M).filter fun k => U*(k+1) ≤ a j ∧ a j-U*(k+1) ∈ Y
  let B := (P.filter (K < ·)).biUnion fun p =>
    (range M).filter fun k => p ∣ a j-U*(k+1)
  have t : 0 ≤ ∑ p ∈ P.filter (K < ·), 1 / ((p-1:ℕ):ℝ) := sum_nonneg fun _ _ => by positivity
  by_cases z : a j ≤ U*M+5
  · rw [if_pos z,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have h4 : 4 ≤ j := by
    by_contra! h
    rw [raw_seed ha h] at z
    omega
  have b : range M ⊆ A ∪ B := by
    intro k hk
    have le := Nat.mul_le_mul_left U (show k+1 ≤ M from mem_range.mp hk)
    let v := a j - U*(k+1)
    have pos : 1 < v := by unfold v; omega
    have lt : v < a j := Nat.sub_lt (by omega) (Nat.mul_pos u (by omega))
    have eq : v + U*(k+1) = a j := Nat.sub_add_cancel (by omega)
    rw [mem_union]
    by_cases ok : ∀ i < j, Adjacent (position i) (position j) → Nat.Coprime v (a i)
    · left
      have used : ∃ i < j, a i = v := by
        by_contra! no
        exact lt.not_ge ((ha.2.2.2.2 j h4).2 (show Eligible a j v from ⟨pos,no,ok⟩))
      obtain ⟨i,hi,ei⟩ := used
      have ci : C (a i) := by
        rw [ei]
        exact stay v k (eq.symm ▸ cj : C (v+U*(k+1)))
      exact mem_filter.mpr ⟨hk, by omega, mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr (lt_trans hi hj),ci⟩,ei⟩⟩
    right
    push Not at ok
    obtain ⟨i,hi,adj,bad⟩ := ok
    obtain ⟨p,pr,pv,pi⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have nt : ¬ p ∣ a j := fun b =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,b,pi⟩) ((ha.2.2.2.2 j h4).1.2.2 i hi adj)
    have gt : K < p := by
      by_contra! small
      have ne : p ≠ q := fun e => dq h4 i hi adj (e ▸ pi)
      have e := dvd_mul_of_dvd_left (use p pr small ne) (k+1)
      exact nt (eq ▸ dvd_add pv e)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨captures h4 i hi adj p (by omega) pr pi,gt⟩,mem_filter.mpr ⟨hk,pv⟩⟩
  have d := (card_le_card b).trans (card_union_le _ _)
  rw [card_range] at d
  have d' : (M:ℝ) ≤ (A.card:ℝ) + B.card := by exact_mod_cast d
  rw [if_neg z,mul_zero,add_zero,add_assoc]
  exact d'.trans (add_le_add le_rfl (by_price clear P good (by omega)))

section
variable {a : ℕ → ℕ}
    (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))

include ha

theorem low_count (J : Finset ℕ) (m : ℕ) :
    ∑ j ∈ J, (if a j ≤ m then (1:ℝ) else 0) ≤ (m:ℝ) := by
  have t : (J.filter (fun j => a j ≤ m)).image a ⊆ Ioc 0 m := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (raw_one_lt ha j),(mem_filter.mp hj).2⟩
  have k := card_le_card t
  rw [card_image_of_injective _ (raw_injective ha),Nat.card_Ioc,tsub_zero] at k
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast k

set_option maxHeartbeats 800000 in
theorem shift {q U K t n : ℕ} (hq : q.Prime)
    (u : 0 < U) (cop : Nat.Coprime q U) (k2 : 2 ≤ K)
    (use : ∀ p : ℕ, p.Prime → p ≤ K → p ≠ q → p ∣ U)
    (clear : ∀ p : ℕ, p.Prime → K < p → Nat.Coprime p U)
    (C : ℕ → Prop) (stay : ∀ v k : ℕ, C (v+U*(k+1)) → C v)
    (J : Finset ℕ) (sub : J ⊆ range n)
    (member : ∀ j ∈ J, C (a j)) (res : ∀ j ∈ J, q ∣ a j+t)
    (free : ∀ j ∈ J, 4 ≤ j → ∀ i < j, Adjacent (position i) (position j) → ¬ q ∣ a i)
    (D : ℕ) :
    let w := fun n => ∏ i ∈ (range n).filter
      (fun i => 4 ≤ n ∧ Adjacent (position i) (position n)), a i
    let P := fun n => ((Ioc 2 (w n)).filter Nat.Prime).filter (· ∣ w n)
    (D:ℝ)*((q:ℝ)*J.card - (((range n).filter fun j => C (a j)).card:ℝ)) ≤
      (D:ℝ)*q * ((∑ j ∈ range n, ∑ p ∈ (P j).filter (K < ·), 1 / ((p-1:ℕ):ℝ)) +
        (U:ℝ)*D*q + 5) + ∑ j ∈ range n, ((P j).card:ℝ) := by
  intro w P
  let Y := (range n).filter fun j => C (a j)
  let M := D*q
  have good (j : ℕ) (p : ℕ) (hp : p ∈ P j) : 2 < p ∧ p.Prime :=
    ⟨(mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,
      (mem_filter.mp (mem_filter.mp hp).1).2⟩
  have captures (j : ℕ) (h4 : 4 ≤ j) (i : ℕ) (hi : i < j)
      (adj : Adjacent (position i) (position j)) (p : ℕ) (big : 2 < p)
      (hp : p.Prime) (hp' : p ∣ a i) : p ∈ P j := by
    have d : p ∣ w j := hp'.trans (dvd_prod_of_mem a
      (mem_filter.mpr ⟨mem_range.mpr hi,h4,adj⟩))
    have pw : 0 < w j := prod_pos fun l _ => Nat.zero_lt_of_lt (raw_one_lt ha l)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨big,Nat.le_of_dvd pw d⟩,hp⟩,d⟩
  have b := sum_le_sum (s := J) fun j hj =>
    one_shift (M := M) ha (P j) (good j) (captures j) u stay k2 use clear
      (mem_range.mp (sub hj)) (member j hj) (free j hj)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at b
  have eq := offset_upper (t := t) hq cop (J.image a) (Y.image a) D (by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact res j hj)
  rw [sum_image (raw_injective ha).injOn,card_image_of_injective _ (raw_injective ha)] at eq
  have dest : ∑ j ∈ J, (((range M).filter fun k =>
      U*(k+1) ≤ a j ∧ a j-U*(k+1) ∈ Y.image a).card:ℝ) ≤ (Y.card:ℝ)*D := by
    exact_mod_cast eq
  have lo := low_count ha J (U*M+5)
  have r := sum_le_sum_of_subset_of_nonneg (f := fun j =>
    ∑ p ∈ (P j).filter (K < ·), 1 / ((p-1:ℕ):ℝ))
    sub (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  have f := sum_le_sum_of_subset_of_nonneg (f := fun j => ((P j).card:ℝ))
    sub (fun _ _ _ => by positivity)
  have z : (J.card : ℝ) * M ≤ (Y.card:ℝ) * D +
      M * (∑ j ∈ range n, ∑ p ∈ (P j).filter (K < ·), 1 / ((p-1:ℕ):ℝ)) +
      (∑ j ∈ range n, ((P j).card:ℝ)) + M * ((U * M+5:ℕ) : ℝ) := by
    refine b.trans (add_le_add (add_le_add (add_le_add dest ?_) f) ?_)
    · exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _)
  unfold M Y at z
  push_cast at z
  linarith only [z]

set_option maxHeartbeats 800000 in
theorem disparity (h1 : H1) {q t m : ℕ} (hq : q.Prime) (hm : 0 < m)
    (hqm : Nat.Coprime q m) (C : ℕ → Prop)
    (stay : ∀ v w : ℕ, m ∣ w → C (v+w) → C v)
    (J : ℕ → Finset ℕ) (sub : ∀ n, J n ⊆ range n)
    (member : ∀ n, ∀ j ∈ J n, C (a j))
    (res : ∀ n, ∀ j ∈ J n, q ∣ a j+t)
    (free : ∀ n, ∀ j ∈ J n, 4 ≤ j → ∀ i < j, Adjacent (position i) (position j) → ¬ q ∣ a i)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (q:ℝ)*(J n).card - (((range n).filter fun j => C (a j)).card:ℝ) ≤ ε*n+B := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  let z := ε/(3*q)
  have zp : 0 < z := by unfold z; positivity
  obtain ⟨k,hk,ht⟩ := (h1 a ha).1 z zp (m+2)
  obtain ⟨u,up,mu,s,g,clr⟩ := choose_stride hq hm hqm (by omega : m ≤ k)
  obtain ⟨L,le⟩ := exists_nat_gt (3*(q:ℝ)*u*q/ε)
  have lp : 0 < (L:ℝ) := lt_of_le_of_lt (by positivity) le
  have hl : 0 < L := by exact_mod_cast lp
  let r := ε/(3*L)
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨R,p,er⟩ := (h1 a ha).2.1 r rp
  refine ⟨q*(z*36+(u:ℝ)*q+5) + L*R, by positivity, fun n => ?_⟩
  refine le_trans (b := (q:ℝ)*(z*((n:ℝ)+36) + u*((n:ℝ)/L + 1)*q + 5) + L*(r*n+R)) ?_ ?_
  · let D := n/L+1
    have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0<D from Nat.succ_pos _)
    have hn : (n:ℝ) ≤ D*(L:ℝ) := by
      have e := Nat.lt_mul_div_succ n hl
      rw [mul_comm] at e
      exact_mod_cast e.le
    have hd : (D:ℝ) ≤ (n:ℝ)/L + 1 := by
      unfold D
      push_cast
      gcongr
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
    apply le_of_mul_le_mul_left _ hp
    apply (shift ha hq up s (by omega : 2 ≤ k) g clr C
      (fun v i => stay v _ (dvd_mul_of_dvd_left mu (i+1)))
      (J n) (sub n) (member n) (res n) (free n) D).trans
    rw [mul_add (D:ℝ) (q*_ : ℝ),← mul_assoc,← mul_assoc (D:ℝ) (L:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (ht n) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity))) le_rfl) (by positivity))
      ((er n).trans (mul_le_mul_of_nonneg_right hn (by positivity)))
  have e : (q:ℝ) * z = ε/3 := by unfold z; field_simp
  have f : (L:ℝ) * r = ε/3 := by unfold r; field_simp
  have d : (q:ℝ)*u*q/L ≤ ε/3 := by
    rw [div_le_iff₀ lp]
    linarith only [(div_lt_iff₀ he).mp le]
  have k1 := mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) n)
  have k2 := congrArg (fun x : ℝ => x * n) e
  have k3 := congrArg (fun x : ℝ => x * n) f
  simp only [div_eq_mul_inv] at k1 ⊢
  linarith only [k1,k2,k3]

end


section
variable {a : ℕ → ℕ}
    (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))

include ha

/- At odd stages having no earlier even neighbour, all small-prime
conditions permit a change of parity. There are at most n/2 + o(n)
such stages. Each even label accounts for at most five other stages
when counting its own position and all its later neighbours. -/
set_option maxHeartbeats 600000 in
theorem evens (h1 : H1) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (n:ℝ) ≤
      10*(((range n).filter fun j => 2 ∣ a j).card:ℝ) + ε*n+B := by
  let F := fun j => (¬ 2 ∣ a j) ∧
    (4 ≤ j → ∀ i < j, Adjacent (position i) (position j) → ¬ 2 ∣ a i)
  let J := fun n => (range n).filter F
  have res : ∀ n, ∀ j ∈ J n, 2 ∣ a j+1 := by
    intro n j hj
    have d := (mem_filter.mp hj).2.1
    omega
  obtain ⟨B,hB,H⟩ := disparity ha h1 Nat.prime_two (show 0 < 1 by decide)
    (Nat.coprime_one_right _) (fun _ => True) (fun _ _ _ _ => trivial)
    J (fun _ => filter_subset _ _) (fun _ _ _ => trivial) res
    (fun _ _ hj => (mem_filter.mp hj).2.2) ε he
  refine ⟨B,hB,fun n => ?_⟩
  let f := fun j => if 2 ∣ a j then (1:ℝ) else 0
  have non : ∀ i, 0 ≤ f i := by intro i; unfold f; split <;> norm_num
  have z := (h1 a ha).2.2 f non n
  let S := fun j => (range j).filter (fun i => 4 ≤ j ∧ Adjacent (position i) (position j))
  have b : ∑ _ ∈ range n, (1:ℝ) ≤
      ∑ j ∈ range n, ((if F j then (1:ℝ) else 0)+f j + ∑ i ∈ S j, f i) := by
    refine sum_le_sum fun j _ => ?_
    have nn := sum_nonneg (s := S j) fun i _ => non i
    by_cases hj : 2 ∣ a j
    · have eq : f j = 1 := if_pos hj
      rw [eq]
      split <;> linarith
    by_cases ok : F j
    · rw [if_pos ok]
      linarith [non j]
    have bad : ¬(4 ≤ j → ∀ i < j, Adjacent (position i) (position j) → ¬ 2 ∣ a i) :=
      fun h => ok ⟨hj,h⟩
    push Not at bad
    obtain ⟨h4,i,hi,adj,even⟩ := bad
    have mem : i ∈ S j := mem_filter.mpr ⟨mem_range.mpr hi,h4,adj⟩
    have l := single_le_sum (f := f) (fun i _ => non i) mem
    rw [show f i = 1 from if_pos even] at l
    rw [if_neg ok]
    linarith [non j]
  have c := H n
  simp at c
  rw [sum_add_distrib,sum_add_distrib] at b
  have d : (n:ℝ) ≤ ((J n).card:ℝ) + 5*(∑ i ∈ range n, f i) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_const,nsmul_eq_mul,mul_one,card_range] at b
    unfold S at b
    unfold J
    linarith only [b,z]
  unfold f at d
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at d
  linarith only [d,c]

end



section
variable {a : ℕ → ℕ}
    (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))

include ha

/-- Adjoining q to the support of m loses at most the deficit in
the marginal count for q, up to a sublinear error. -/
theorem join_prime (h1 : H1) {q m : ℕ} (hq : q.Prime)
    (hm : 0 < m) (cop : Nat.Coprime q m) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (((range n).filter fun j => m ∣ a j).card:ℝ) ≤
      q*(((range n).filter fun j => q*m ∣ a j).card:ℝ) +
      (n - q*(((range n).filter fun j => q ∣ a j).card:ℝ)) + ε*n+B := by
  let J := fun n => ((range n).filter fun j => q ∣ a j).filter fun j => ¬m ∣ a j
  have res : ∀ n, ∀ j ∈ J n, q ∣ a j+0 := fun _ _ hj => (mem_filter.mp (mem_filter.mp hj).1).2
  obtain ⟨B,hB,H⟩ := disparity ha h1 hq hm cop (fun v => ¬m ∣ v)
    (fun _ _ d no h => no (dvd_add h d)) J
    (fun _ => (filter_subset _ _).trans (filter_subset _ _))
    (fun _ _ hj => (mem_filter.mp hj).2) res (by
      intro n j hj h4 i hi adj d
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,res n j hj,d⟩)
        ((ha.2.2.2.2 j h4).1.2.2 i hi adj)) ε he
  refine ⟨B,hB,fun n => ?_⟩
  let Q := (range n).filter fun j => q ∣ a j
  have eq : Q.filter (fun j => m ∣ a j) = (range n).filter (fun j => q*m ∣ a j) := by
    ext j
    simp only [Q,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,cop.mul_dvd_of_dvd_of_dvd h.1.2 h.2⟩
    · exact fun h => ⟨⟨h.1,(dvd_mul_right q m).trans h.2⟩,(dvd_mul_left m q).trans h.2⟩
  have left := (range n).card_filter_add_card_filter_not (fun j => m ∣ a j)
  rw [card_range] at left
  have right := Q.card_filter_add_card_filter_not (fun j => m ∣ a j)
  rw [eq] at right
  have l := congrArg (Nat.cast (R := ℝ)) left
  have r := congrArg (Nat.cast (R := ℝ)) right
  simp only [Nat.cast_add] at l r
  have h : (q:ℝ)*(J n).card -
      (((range n).filter fun j => ¬m ∣ a j).card:ℝ) ≤ ε*n+B := by
    refine le_trans (sub_le_sub_left ?_ _) (H n)
    apply Nat.cast_le.mpr
    exact le_of_eq (congrArg Finset.card (filter_congr_decidable (range n)
      (fun j => ¬m ∣ a j) (fun _ => Classical.propDecidable _)))
  unfold J at h
  unfold Q at r
  rw [← r]
  linarith only [h,l]

end



section
variable {a : ℕ → ℕ}
    (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))

include ha

/- With P the product of the odd primes in S and d a common upper
bound for their deficits n - q N_q, we obtain
    n ≤ 10 P N_{2P} + 5 (P-1) d + o(n).
The coefficient follows from 5(P-1) + 10P ≤ 5(qP-1) for q ≥ 3. -/
set_option maxHeartbeats 800000 in
theorem finite_support (h1 : H1) (S : Finset ℕ)
    (good : ∀ q ∈ S, q.Prime ∧ 2 < q) (ε : ℝ) (he : 0 < ε) :
    let P := ∏ q ∈ S, q
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ d : ℝ, 0 ≤ d →
      (∀ q ∈ S, (n:ℝ) ≤ q*(((range n).filter fun j => q ∣ a j).card:ℝ)+d) →
      (n:ℝ) ≤ 10*P*(((range n).filter fun j => 2*P ∣ a j).card:ℝ)
        + 5*((P:ℝ)-1)*d + ε*n+B := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨B,hB,H⟩ := evens ha h1 ε he
    refine ⟨B,hB,fun n _ _ _ => ?_⟩
    simpa using H n
  | @insert q S hq ih =>
    obtain ⟨pr,gt⟩ := good q (mem_insert_self _ _)
    have old : ∀ p ∈ S, p.Prime ∧ 2 < p := fun p hp => good p (mem_insert_of_mem hp)
    let P := ∏ p ∈ S, p
    have pos : 0 < P := prod_pos fun p hp => (old p hp).1.pos
    have pos' : 0 < (P:ℝ) := by exact_mod_cast pos
    have cop : Nat.Coprime q (2*P) := by
      refine Nat.Coprime.mul_right (pr.coprime_iff_not_dvd.mpr ?_) ?_
      · exact fun d => gt.not_ge (Nat.le_of_dvd (by decide : 0 < 2) d)
      apply coprime_prod
      intro p hp
      exact (Nat.coprime_primes pr (old p hp).1).mpr (fun e => hq (e.symm ▸ hp))
    obtain ⟨B,b,I⟩ := ih old (ε/2) (by positivity)
    obtain ⟨C,c,J⟩ := join_prime ha h1 pr (by positivity : 0 < 2*P) cop
      (ε/(20*P)) (by positivity)
    refine ⟨B+10*P*C,by positivity,?_⟩
    intro n d hd H
    have i := I n d hd (fun p hp => H p (mem_insert_of_mem hp))
    have j := J n
    have z := H q (mem_insert_self _ _)
    have k : (((range n).filter fun j => 2*P ∣ a j).card:ℝ) ≤
        q*(((range n).filter fun j => q*(2*P) ∣ a j).card:ℝ)
        + d + ε/(20*P)*n+C := by linarith only [j,z]
    have w := mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ 10*P)
    have t : 10*(P:ℝ)*(ε/(20*P)) = ε/2 := by field_simp; ring
    have r := congrArg (fun x : ℝ => x*n) t
    have g : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    have f := mul_le_mul_of_nonneg_right g (mul_nonneg pos'.le hd)
    rw [prod_insert hq, Nat.cast_mul, show 2*(q*P) = q*(2*P) by ring]
    unfold P at *
    linarith only [i,w,r,f]

/-- Every finite set of odd primes occurs jointly with 2 on
arbitrarily large labels. -/
theorem large_support (h1 : H1) (h2 : H2) (v : ℕ) :
    ∃ j, v < a j ∧ 2 ∣ a j ∧ ∀ p : ℕ, p.Prime → 2 < p → p ≤ v → p ∣ a j := by
  let S := (Ioc 2 v).filter Nat.Prime
  let P := ∏ q ∈ S, q
  have good : ∀ q ∈ S, q.Prime ∧ 2 < q := fun _ h =>
    ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).1⟩
  have pos : 0 < P := prod_pos fun q h => (good q h).1.pos
  have pos' : 0 < (P:ℝ) := by exact_mod_cast pos
  obtain ⟨B,hB,H⟩ := finite_support ha h1 S good (1/4) (by norm_num)
  obtain ⟨R,hR⟩ := exists_nat_gt (2*(10*(P:ℝ)*v+B))
  obtain ⟨n,hn,A⟩ := h2 a ha v (1/(20*P)) (by positivity) R
  let X := (range n).filter fun j => 2*P ∣ a j
  have k := H n (1/(20*P)*n) (by positivity) (fun q h =>
    A q (good q h).1 (good q h).2 (mem_Ioc.mp (mem_filter.mp h).1).2)
  have f : 5*((P:ℝ)-1)*(1/(20*P)*n) ≤ (1/4:ℝ)*n := by
    have w : 5*(P:ℝ)*(1/(20*P)*n) = (1/4:ℝ)*n := by field_simp; ring
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self (P:ℝ) (by norm_num : (0:ℝ) ≤ 1)) (by norm_num : (0:ℝ) ≤ 5))
      (show (0:ℝ) ≤ 1/(20*P)*n by positivity)).trans w.le
  have many : v < X.card := by
    by_contra! h
    have d := mul_le_mul_of_nonneg_left
      (show (X.card:ℝ) ≤ v by exact_mod_cast h) (by positivity : (0:ℝ) ≤ 10*P)
    have zz : (R:ℝ) < n := by exact_mod_cast hn
    unfold X at d
    unfold P at *
    linarith only [hR,zz,k,d,f]
  obtain ⟨j,hj,big⟩ : ∃ j ∈ X, v < a j := by
    by_contra! h
    have l := low_count ha X v
    have d : ∑ j ∈ X, (if a j ≤ v then (1:ℝ) else 0) = (X.card:ℝ) := by
      calc
        _ = ∑ _ ∈ X, (1:ℝ) := sum_congr rfl fun j hj => if_pos (h j hj)
        _ = _ := by simp
    rw [d] at l
    exact many.not_ge (by exact_mod_cast l)
  have dvd : 2*P ∣ a j := (mem_filter.mp hj).2
  refine ⟨j,big,(dvd_mul_right 2 _).trans dvd,fun p pr gt le => ?_⟩
  have dp : p ∣ P := dvd_prod_of_mem id (s := S)
    (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,le⟩,pr⟩)
  exact (dvd_mul_of_dvd_right dp _).trans dvd
end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257338.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := exists_raw
  refine ⟨a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, ?_⟩
  intro v hv
  obtain ⟨j,big,two,odd⟩ := large_support ha h1 h2 (v+5)
  have late : 4 ≤ j := by
    by_contra! h
    rw [raw_seed ha h] at big
    omega
  have greedy := ha.2.2.2.2 j late
  by_contra! h
  have elig : Eligible a j v := by
    refine ⟨hv,fun i _ => h i,fun i hi adj => ?_⟩
    by_contra bad
    obtain ⟨p,hp,pv,pi⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have d : p ∣ a j := by
      rcases hp.two_le.eq_or_lt with eq|lt
      · exact eq ▸ two
      exact odd p hp lt ((Nat.le_of_dvd (by omega : 0 < v) pv).trans (by omega))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,d,pi⟩) (greedy.1.2.2 i hi adj)
  have := greedy.2 elig
  omega


end OMA.R_oeis_a257338_R2
