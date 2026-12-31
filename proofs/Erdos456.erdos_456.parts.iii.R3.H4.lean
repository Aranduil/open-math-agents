import OMAReductions.R_Erdos456_erdos_456_parts_iii_R3

open Nat Erdos456

namespace UniqueTotient

def SieveBound : Prop :=
  ∀ B : ℕ, ∃ (X R : ℕ) (T : Finset ℕ), B < X ∧ 36 ^ 105 * (2 * X) < T.card * R ∧
    ∀ n ∈ T, X < n ∧ n ≤ 2 * X ∧
      (∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
        Nat.Prime (36 ^ i * n + 1) ∧ Nat.Prime (36 ^ j * n + 1)

open Finset Filter

/- 先把斜率 A 的线性式在剩余类上的计数换成普通素数在模 A * d 的计数。 -/
def ap (X A q a : ℕ) : ℕ :=
  ((Ioc (A * X + 1) (A * (2 * X) + 1)).filter
    fun p => p.Prime ∧ p ≡ a [MOD q]).card

lemma ap_reindex (X A d b : ℕ) (ha : 0 < A) :
    ((Ioc X (2 * X)).filter (fun n =>
      (A * n + 1).Prime ∧ n ≡ b [MOD d])).card =
      ap X A (A * d) (A * b + 1) := by
  unfold ap
  apply Finset.card_bij (fun n _ => A * n + 1)
  · intro n hn
    rcases mem_filter.mp hn with ⟨h, hp, hb⟩
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left hl ha) _, Nat.add_le_add_right
      (Nat.mul_le_mul_left _ hu) _⟩, hp, (hb.mul_left' A).add_right 1⟩
  · intro n _ m _ he
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel he)
  · intro p hp
    rcases mem_filter.mp hp with ⟨h, hprime, hb⟩
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    have hc : p ≡ 1 [MOD A] :=
      (hb.of_dvd (dvd_mul_right A d)).trans Nat.ModEq.modulus_mul_add
    obtain ⟨n, hn⟩ := hc.symm.dvd'
    have he : A * n + 1 = p := by omega
    rw [← he] at hl hu hprime hb
    have hnb : n ≡ b [MOD d] := Nat.ModEq.mul_left_cancel' ha.ne'
      (Nat.ModEq.add_right_cancel Nat.ModEq.rfl hb)
    exact ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_of_mul_lt_mul_left (by omega : A * X < A * n),
      Nat.le_of_mul_le_mul_left (by omega : A * n ≤ A * (2 * X)) ha⟩, hprime, hnb⟩, he⟩

lemma ap_zero {X A d b : ℕ} (ha : 0 < A) (hd : d ∈ Icc 1 X)
    (h : ¬ (A * b + 1).Coprime (A * d)) : ap X A (A * d) (A * b + 1) = 0 := by
  obtain ⟨h1, h2⟩ := mem_Icc.mp hd
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hI, hpr, hr⟩ := mem_filter.mp hp
  have hlt := (mem_Ioc.mp hI).1
  apply h
  rw [Nat.coprime_iff_gcd_eq_one, ← hr.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
  exact hpr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos ha h1) (by
      have := Nat.mul_le_mul_left A h2
      omega))

noncomputable def weight (D : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, ∑ b ∈ range d, if n ≡ b [MOD d] then c d b else 0

noncomputable def hit (A n : ℕ) : ℝ := if (A * n + 1).Prime then 1 else 0

lemma reindex_weight (X A D : ℕ) (ha : 0 < A) (c : ℕ → ℕ → ℝ) :
    (∑ n ∈ Ioc X (2 * X), weight D c n * hit A n) =
      ∑ d ∈ Icc 1 D, ∑ b ∈ range d, c d b * ap X A (A * d) (A * b + 1) := by
  unfold weight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ap_reindex X A d b ha, mul_comm (c d b), ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : (A * n + 1).Prime <;> simp [hit, hp]

def levels := Finset.Icc 1 105

lemma levels_card : levels.card = 105 := by decide

def good (R n : ℕ) : Prop :=
  (∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
  ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
    (36 ^ i * n + 1).Prime ∧ (36 ^ j * n + 1).Prime

noncomputable def hits (n : ℕ) : ℝ := ∑ i ∈ levels, hit (36 ^ i) n

lemma hits_eq (n : ℕ) : hits n =
    ((levels.filter fun i => (36 ^ i * n + 1).Prime).card : ℝ) := by
  simp [hits, hit]

lemma many_hits (n R : ℕ) (hr : ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r)
    (h : 1 < hits n) : good R n := by
  rw [hits_eq] at h
  have hh : 1 < (levels.filter fun i => (36 ^ i * n + 1).Prime).card := by
    exact_mod_cast h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hh
  simp only [Finset.mem_filter, levels, Finset.mem_Icc] at hi hj
  refine ⟨hr, ?_⟩
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact ⟨i, j, hi.1.1, h', hj.1.2, hi.2, hj.2⟩
  · exact ⟨j, i, hj.1.1, h', hi.1.2, hj.2, hi.2⟩

/- 允许下界权重取负值。第二矩只需控制其正部。 -/
lemma extract (X R : ℕ) (hx : 0 < X) (w : ℕ → ℝ)
    (hr : ∀ n ∈ Ioc X (2 * X), 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r)
    (hm : (∑ n ∈ Ioc X (2 * X), max (w n) 0) + X ≤
      ∑ n ∈ Ioc X (2 * X), w n * hits n)
    (hv : (36 : ℝ) ^ 105 * 2 * 105 ^ 2 * (∑ n ∈ Ioc X (2 * X), max (w n) 0 ^ 2) <
      (R : ℝ) * X) :
    ∃ T : Finset ℕ, 36 ^ 105 * (2 * X) < T.card * R ∧
      ∀ n ∈ T, X < n ∧ n ≤ 2 * X ∧ good R n := by
  classical
  let U := Ioc X (2 * X)
  let T := U.filter (good R)
  let v := fun n => max (w n) 0
  have hgap : (X : ℝ) ≤ ∑ n ∈ T, 105 * v n := by
    rw [show T = U.filter (good R) from rfl, sum_filter]
    rw [← le_sub_iff_add_le', ← sum_sub_distrib] at hm
    refine hm.trans (sum_le_sum fun n hn => ?_)
    have h0 : 0 ≤ hits n := by rw [hits_eq]; positivity
    have hlevels : hits n ≤ 105 := by
      rw [hits_eq]
      exact_mod_cast (card_filter_le _ _).trans_eq levels_card
    have hv0 : 0 ≤ v n := le_max_right _ _
    change w n * hits n - v n ≤ _
    split
    · exact (sub_le_self _ hv0).trans
        ((mul_le_mul (le_max_left _ _) hlevels h0 hv0).trans_eq (mul_comm _ _))
    · rename_i hbad
      by_cases hw : 0 < w n
      · have h1 := le_of_not_gt fun hg => hbad (many_hits n R (hr n hn hw) hg)
        exact sub_nonpos.mpr ((mul_le_of_le_one_right hw.le h1).trans (le_max_left _ _))
      · exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw) h0).trans hv0)
  have hsq : (X : ℝ) ^ 2 ≤ (T.card : ℝ) * (105 ^ 2 * ∑ n ∈ U, v n ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) hgap 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp_rw [mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by norm_num)
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  have ht : 0 < (T.card : ℝ) := by
    by_contra! h
    exact (not_le.mpr (pow_pos hx' 2)) (hsq.trans (mul_nonpos_of_nonpos_of_nonneg h
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))))
  have hreal : (36 : ℝ) ^ 105 * (2 * X) < T.card * (R : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hx'.le
    calc
      _ = 36 ^ 105 * 2 * (X : ℝ) ^ 2 := by ring
      _ ≤ 36 ^ 105 * 2 * (T.card * (105 ^ 2 * ∑ n ∈ U, v n ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = T.card * (36 ^ 105 * 2 * 105 ^ 2 * ∑ n ∈ U, v n ^ 2) := by ring
      _ < T.card * ((R : ℝ) * X) := mul_lt_mul_of_pos_left hv ht
      _ = _ := by ring
  refine ⟨T, by exact_mod_cast hreal, fun n hn => ?_⟩
  obtain ⟨h, hg⟩ := mem_filter.mp hn
  exact ⟨(mem_Ioc.mp h).1, (mem_Ioc.mp h).2, hg⟩

noncomputable def row (c : ℕ → ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ b ∈ range d, |c d b|

noncomputable def expected (A d b : ℕ) (Y : ℝ) : ℝ :=
  if (A * b + 1).Coprime (A * d) then Y / (A * d).totient else 0

noncomputable def model (D A : ℕ) (c : ℕ → ℕ → ℝ) (Y : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D, ∑ b ∈ range d, c d b * expected A d b Y

noncomputable def cap (X A d : ℕ) : ℝ :=
  1 + (X : ℝ) / d + (A : ℝ) * X / (A * d).totient

lemma transfer_row {X A D d : ℕ} (ha : 0 < A) (hd : d ∈ Icc 1 D) (hdx : D ≤ X)
    (c : ℕ → ℕ → ℝ) {Y E : ℝ} (he : 0 ≤ E)
    (herr : ∀ a : ℕ, a.Coprime (A * d) →
      |(ap X A (A * d) a : ℝ) - Y / (A * d).totient| ≤ E) :
    (∑ b ∈ range d, c d b * expected A d b Y) -
      (∑ b ∈ range d, c d b * ap X A (A * d) (A * b + 1)) ≤ row c d * E := by
  unfold row
  rw [← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold expected
  split
  · exact herr _ (by assumption)
  · rename_i h
    have hd' := mem_Icc.mp hd
    rw [ap_zero ha (mem_Icc.mpr ⟨hd'.1, hd'.2.trans hdx⟩) h]
    simpa using he

lemma transfer {X A D : ℕ} (ha : 0 < A) (hdx : D ≤ X)
    (c : ℕ → ℕ → ℝ) (E : ℕ → ℝ) (Y M : ℝ) (hM : 0 < M)
    (he : ∀ d ∈ Icc 1 D, 0 ≤ E d ∧ E d ≤ cap X A d)
    (herr : ∀ d ∈ Icc 1 D, ∀ a : ℕ, a.Coprime (A * d) →
      |(ap X A (A * d) a : ℝ) - Y / (A * d).totient| ≤ E d)
    (hs : M * (∑ d ∈ Icc 1 D, E d) ≤ X / (210 : ℝ))
    (hr : (∑ d ∈ Icc 1 D, row c d ^ 2 * cap X A d) ≤ M * X / 210) :
    model D A c Y - (∑ n ∈ Ioc X (2 * X), weight D c n * hit A n) ≤ (X : ℝ) / 105 := by
  rw [reindex_weight X A D ha, model, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun d hd =>
    transfer_row ha hd hdx c (he d hd).1 (herr d hd)) ?_
  apply le_of_mul_le_mul_left _ hM
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (row c d ^ 2 * cap X A d + M * (M * E d)) := by
      refine sum_le_sum fun d hd => ?_
      have h := mul_le_mul_of_nonneg_left (he d hd).2 (sq_nonneg (row c d))
      have hh := mul_nonneg (sq_nonneg (row c d - M)) (he d hd).1
      nlinarith only [h, hh, mul_nonneg (sq_nonneg M) (he d hd).1,
        mul_nonneg (sq_nonneg (row c d)) (he d hd).1]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hr, mul_le_mul_of_nonneg_left hs hM.le]

/- 以下两个命题互相独立。前者只涉及单个剩余类的素数分布，后者的主项
   只依赖模数、剩余类和欧拉函数，无需计算任何线性式是否为素数。 -/
noncomputable def level (X : ℕ) : ℕ := ⌊(X : ℝ) ^ ((4999 : ℝ) / 10000)⌋₊

def density (X A : ℕ) (Y : ℝ) : Prop :=
  (99999 : ℝ) / 100000 * (A * (X : ℝ) / Real.log X) ≤ Y ∧ Y ≤ (A : ℝ) * X

def Distribution : Prop :=
  ∀ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ i ∈ levels,
    let A := 36 ^ i
    ∃ (Y : ℝ) (E : ℕ → ℝ), density X A Y ∧
      (∀ d ∈ Icc 1 (level X), 0 ≤ E d ∧ E d ≤ cap X A d) ∧
      (∀ d ∈ Icc 1 (level X), ∀ a : ℕ, a.Coprime (A * d) →
        |(ap X A (A * d) a : ℝ) - Y / (A * d).totient| ≤ E d) ∧
      Real.log X ^ K * (∑ d ∈ Icc 1 (level X), E d) ≤ X / (210 : ℝ)

def LocalWeights : Prop :=
  ∃ K : ℕ, ∃ᶠ X : ℕ in atTop,
    ∃ (R : ℕ) (c : ℕ → ℕ → ℝ),
      let w := weight (level X) c
      (∀ n ∈ Ioc X (2 * X), 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
      ((36 : ℝ) ^ 105 * 2 * 105 ^ 2 * (∑ n ∈ Ioc X (2 * X), max (w n) 0 ^ 2) <
          (R : ℝ) * X) ∧
      (∀ i ∈ levels, (∑ d ∈ Icc 1 (level X), row c d ^ 2 * cap X (36 ^ i) d) ≤
          Real.log X ^ K * X / 210) ∧
      (∀ Y : ℕ → ℝ, (∀ i ∈ levels, density X (36 ^ i) (Y i)) →
        (∑ n ∈ Ioc X (2 * X), max (w n) 0) + 2 * X ≤
          ∑ i ∈ levels, model (level X) (36 ^ i) c (Y i))

theorem of_distribution_and_weights (hd : Distribution) (hl : LocalWeights) :
    SieveBound := by
  intro B
  obtain ⟨K, hK⟩ := hl
  obtain ⟨X, ⟨R, c, hr, hv, hrow, hmain⟩, hbig, hdist⟩ :=
    (hK.and_eventually ((eventually_gt_atTop (B + 1)).and (hd K))).exists
  have hx : 1 < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hD : level X ≤ X := by
    apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le hx.le (by norm_num)
  have hM := pow_pos (Real.log_pos hx) K
  dsimp only at hdist
  choose! Y E hY he herr hs using hdist
  have hb := sum_le_sum (s := levels) (fun i hi =>
    transfer (A := 36 ^ i) (by positivity) hD c (E i) (Y i) _ hM
      (he i hi) (herr i hi) (hs i hi) (hrow i hi))
  rw [sum_sub_distrib, sum_const, levels_card, nsmul_eq_mul, sum_comm (s := levels)
    (t := Ioc X (2 * X))] at hb
  simp_rw [← mul_sum] at hb
  have hm : (∑ n ∈ Ioc X (2 * X), max (weight (level X) c n) 0) + X ≤
      ∑ n ∈ Ioc X (2 * X), weight (level X) c n * hits n := by
    unfold hits
    push_cast at hb
    linarith only [hb, hmain Y hY]
  obtain ⟨T, hsize, hT⟩ := extract X R (by omega) _ hr hm hv
  exact ⟨X, R, T, by omega, hsize, hT⟩


/- 从普通的 Bombieri–Vinogradov 估计转到各斜率的剩余类。
   将端点取作 N+1，使区间与 A*n+1 的像完全一致。 -/
def cutSet (N q a : ℕ) :=
  (range (N + 2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]

lemma cut_diff (X A q a : ℕ) : (ap X A q a : ℝ) =
    ((cutSet (A * (2 * X)) q a).card : ℝ) - (cutSet (A * X) q a).card := by
  have h : A * X ≤ A * (2 * X) := Nat.mul_le_mul_left A (by omega)
  have hsub : cutSet (A * X) q a ⊆ cutSet (A * (2 * X)) q a := by
    intro p hp
    simp only [cutSet, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have he : (Ioc (A * X + 1) (A * (2 * X) + 1)).filter
      (fun p => p.Prime ∧ p ≡ a [MOD q]) =
      cutSet (A * (2 * X)) q a \ cutSet (A * X) q a := by
    ext p
    simp only [mem_filter, mem_Ioc, cutSet]
    grind
  rw [ap, he, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]

lemma ap_cap {X A d : ℕ} (ha : 0 < A) (hd : 0 < d) (a : ℕ) :
    (ap X A (A * d) a : ℝ) ≤ 1 + (X : ℝ) / d := by
  let q := A * d
  let u := A * X + 1
  have hm : ap X A q a ≤ (range (X / d + 1)).card := by
    unfold ap
    apply Finset.card_le_card_of_injOn (fun p => (p - u) / q)
    · intro p hp
      have hpu := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hdiff : p - u ≤ A * X := by
        dsimp [u]
        rw [show A * (2 * X) = A * X + A * X by ring] at hpu
        omega
      apply mem_range.mpr
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right hdiff).trans_eq
        (Nat.mul_div_mul_left X d ha))
    · intro p hp t ht he
      obtain ⟨hI, _, hp'⟩ := mem_filter.mp hp
      obtain ⟨hJ, _, ht'⟩ := mem_filter.mp ht
      have hu : u ≤ p := (mem_Ioc.mp hI).1.le
      have hv : u ≤ t := (mem_Ioc.mp hJ).1.le
      have hm : (p-u) % q = (t-u) % q := (hp'.trans ht'.symm).sub_right hu hv
      dsimp only at he
      have eq : p-u = t-u := by
        calc
          _ = (p-u) % q + q * ((p-u) / q) := (Nat.mod_add_div _ _).symm
          _ = (t-u) % q + q * ((t-u) / q) := by rw [hm, he]
          _ = _ := Nat.mod_add_div _ _
      omega
  rw [card_range] at hm
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
    apply (le_div_iff₀ hd').2
    exact_mod_cast Nat.div_mul_le_self X d
  rw [add_comm]
  calc
    _ ≤ ((X / d + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    _ ≤ _ := by push_cast; gcongr

noncomputable def wide (N : ℕ) := ⌊(N : ℝ) ^ ((49995 : ℝ) / 100000)⌋₊

/-- 以 π(N+1) 为中心的估计，只用一个固定的分布水平。 -/
def BV : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ,
    (∀ q : ℕ, 0 ≤ E q) ∧
    (∀ q ∈ Icc 1 (wide N), ∀ a : ℕ, a.Coprime q →
      |((cutSet N q a).card : ℝ) - (primeCounting (N+1) : ℝ) / q.totient| ≤ E q) ∧
    Real.log N ^ k * (∑ q ∈ Icc 1 (wide N), E q) ≤ N

def PrimeDensity : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (999999 : ℝ) / 1000000 * (N / Real.log N) ≤
      (primeCounting (2*N+1) : ℝ) - primeCounting (N+1)

lemma level_dilation (A : ℕ) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, A * level X ≤ wide (A * X) := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 20000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (A : ℝ))] with X h
  unfold wide
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20000) * (X : ℝ) ^ ((4999 : ℝ) / 10000) :=
      mul_le_mul h (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ = (X : ℝ) ^ ((49995 : ℝ) / 100000) := by
      rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.le_mul_of_pos_left X ha)) (by norm_num)

lemma dilate_sum {D N A : ℕ} (ha : 0 < A) (hb : A * D ≤ N)
    (E : ℕ → ℝ) (h : ∀ q, 0 ≤ E q) :
    (∑ d ∈ Icc 1 D, E (A * d)) ≤ ∑ q ∈ Icc 1 N, E q := by
  have hi : Set.InjOn (fun d => A * d) (↑(Icc 1 D) : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he
  rw [← Finset.sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => h q)
  intro q hq
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
  exact mem_Icc.mpr ⟨mul_pos ha (mem_Icc.mp hd).1,
    (Nat.mul_le_mul_left A (mem_Icc.mp hd).2).trans hb⟩

lemma one_cut (hb : BV) (K A : ℕ) (ha : 0 < A) (S : ℕ) (hs : 0 < S) (hsa : S ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧
      (∀ q ∈ Icc 1 (A * level X), ∀ a : ℕ, a.Coprime q →
        |((cutSet (A * X) q a).card : ℝ) -
          (primeCounting (A * X + 1) : ℝ) / q.totient| ≤ E q) ∧
      Real.log X ^ K * (∑ d ∈ Icc 1 (level X), E (S * d)) ≤ X / (840 : ℝ) := by
  have ht : Tendsto (fun x : ℕ => A * x) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => Nat.le_mul_of_pos_left x ha) tendsto_id
  have ht' : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (hb (K+1)), level_dilation A ha, eventually_gt_atTop 1,
    ht'.eventually (eventually_ge_atTop (840 * A : ℝ))] with X hp hlev hx hl
  obtain ⟨E, he, he1, he2⟩ := hp
  refine ⟨E, he, fun q hq => he1 q (Icc_subset_Icc le_rfl hlev hq), ?_⟩
  have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
  have lx := Real.log_pos hx'
  have lz : Real.log X ≤ Real.log ((A * X : ℕ) : ℝ) := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_left X ha)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 840 * A)
  calc
    _ ≤ Real.log ((A * X : ℕ) : ℝ) *
        (Real.log ((A * X : ℕ) : ℝ) ^ K * ∑ q ∈ Icc 1 (wide (A * X)), E q) := by
      have hsum := dilate_sum hs ((Nat.mul_le_mul_right (level X) hsa).trans hlev) E he
      have ep : 0 ≤ ∑ d ∈ Icc 1 (level X), E (S * d) := sum_nonneg fun d _ => he _
      have lp : 0 < Real.log ((A * X : ℕ) : ℝ) := lx.trans_le lz
      exact mul_le_mul (hl.trans lz) (mul_le_mul (pow_le_pow_left₀ lx.le lz K)
        hsum ep (by positivity)) (by positivity) lp.le
    _ = Real.log ((A * X : ℕ) : ℝ) ^ (K+1) * ∑ q ∈ Icc 1 (wide (A * X)), E q :=
      by ring
    _ ≤ _ := he2.trans (by push_cast; exact le_of_eq (by ring))

lemma count_bound (N : ℕ) :
    (primeCounting (2*N+1) : ℝ) - primeCounting (N+1) ≤ N := by
  have h : primesLE (N+1) ⊆ primesLE (2*N+1) := by
    intro p hp
    rw [mem_primesLE] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hc : (primesLE (2*N+1) \ primesLE (N+1)).card ≤ (Ioc (N+1) (2*N+1)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hhi, hprime⟩ := Nat.mem_primesLE.mp hp₁
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun hle => hp₂ (Nat.mem_primesLE.mpr ⟨hle, hprime⟩), hhi⟩
  rw [card_sdiff_of_subset h, Nat.card_Ioc, primesLE_card_eq_primeCounting,
    primesLE_card_eq_primeCounting] at hc
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : primeCounting (2*N+1) ≤ N + primeCounting (N+1))

lemma density_dilation (hp : PrimeDensity) (A : ℕ) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, density X A
      ((primeCounting (2*A*X+1) : ℝ) - primeCounting (A*X+1)) := by
  have ht : Tendsto (fun x : ℕ => A * x) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => Nat.le_mul_of_pos_left x ha) tendsto_id
  have ht' : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hp, eventually_gt_atTop 1,
    ht'.eventually (eventually_ge_atTop (1000000 * Real.log A))] with X hp' hx hl
  rw [mul_assoc]
  constructor
  · refine le_trans ?_ hp'
    have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
    have lx := Real.log_pos hx'
    have lz : 0 < Real.log ((A * X : ℕ) : ℝ) :=
      lx.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left X ha))
    rw [Nat.cast_mul] at lz ⊢
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ lx lz,
      Real.log_mul (by positivity) (by positivity)]
    have hid : (99999 : ℝ) / 100000 * (Real.log A + Real.log X) ≤
        999999 / 1000000 * Real.log X := by linarith only [lx, hl]
    convert mul_le_mul_of_nonneg_left hid (by positivity : (0 : ℝ) ≤ A * (X : ℝ)) using 1 <;> ring
  · simpa only [Nat.cast_mul] using count_bound (A*X)

theorem distribution (hb : BV) (hp : PrimeDensity) : Distribution := by
  intro K
  apply (eventually_all_finset levels).mpr
  intro i _
  let A := 36 ^ i
  have ha : 0 < A := by unfold A; positivity
  have ha2 : A ≤ 2 * A := by omega
  filter_upwards [one_cut hb K A ha A ha le_rfl, one_cut hb K (2*A) (by omega) A ha ha2,
    density_dilation hp A ha, eventually_gt_atTop 1] with X h1 h2 hY hx
  obtain ⟨E, he, he1, he2⟩ := h1
  obtain ⟨F, hf, hf1, hf2⟩ := h2
  let Y := (primeCounting (2*A*X+1) : ℝ) - primeCounting (A*X+1)
  have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
  have lx := Real.log_pos hx'
  have hy : 0 ≤ Y := le_trans (by positivity) hY.1
  let G := fun d => min (F (A*d) + E (A*d)) (cap X A d)
  refine ⟨Y, G, hY, ?_, ?_, ?_⟩
  · intro d _
    exact ⟨le_min (add_nonneg (hf _) (he _)) (by unfold cap; positivity), min_le_right _ _⟩
  · intro d hd a hac
    have hd' := mem_Icc.mp hd
    have hq : A*d ∈ Icc 1 (A * level X) :=
      mem_Icc.mpr ⟨mul_pos ha hd'.1, Nat.mul_le_mul_left A hd'.2⟩
    have hq2 := Icc_subset_Icc le_rfl (Nat.mul_le_mul_right (level X) ha2) hq
    apply le_min
    · change |(ap X A (A*d) a : ℝ) - Y / (A*d).totient| ≤ _
      rw [cut_diff, show A * (2 * X) = 2 * A * X by ring]
      unfold Y
      rw [sub_div, sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (hf1 _ hq2 a hac) (he1 _ hq a hac))
    · change |(ap X A (A*d) a : ℝ) - Y / (A*d).totient| ≤ cap X A d
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      exact add_le_add (ap_cap ha hd'.1 a) (div_le_div_of_nonneg_right hY.2 (by positivity))
  · have hG : (∑ d ∈ Icc 1 (level X), G d) ≤
        (∑ d ∈ Icc 1 (level X), F (A*d)) + ∑ d ∈ Icc 1 (level X), E (A*d) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun _ _ => min_le_left _ _
    refine (mul_le_mul_of_nonneg_left hG (pow_nonneg lx.le K)).trans ?_
    rw [mul_add]
    linarith only [he2, hf2, hx']

end UniqueTotient

open UniqueTotient

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R3.H4 := by
  intro hb hp hw
  exact of_distribution_and_weights (distribution hb hp) hw
