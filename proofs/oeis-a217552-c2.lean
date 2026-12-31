import OMAStatements.S_oeis_a217552_c2

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A217552 (Roger Thompson), A217926, A135311
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/345101
-- Credit: @Zihanbubu (construction of the offsets and constant, finite product
-- criterion, and the liminf assembly, adapted from oeis-a217552.R1).
-- The estimates, including the discounted extremal lemma for admissible
-- patterns and the unconditional existence of a first failure, are proved below.
namespace PrimeOffsets
open Finset OMA.S_oeis_a217552_c2
open scoped Classical
noncomputable section

open Filter Real

private def cand (s : ℕ × Finset ℕ) :=
  {x : ℕ | s.1 < x ∧ Admissible (insert x s.2)}

private def build : ℕ → ℕ × Finset ℕ
  | 0 => (0,{0})
  | n+1 =>
    let s := build n
    let y := sInf (cand s)
    (y,insert y s.2)

private theorem extend (s : ℕ × Finset ℕ) (hs : s.1 ∈ s.2) (ha : Admissible s.2) :
    (cand s).Nonempty := by
  let y := s.1+(s.2.card+1).factorial
  refine ⟨y,Nat.lt_add_of_pos_right (Nat.factorial_pos _),fun p hp => ?_⟩
  by_cases small : p ≤ s.2.card+1
  · obtain ⟨r,hr,f⟩ := ha p hp
    refine ⟨r,hr,fun x hx => ?_⟩
    rcases mem_insert.mp hx with eq|m
    · rw [eq]
      unfold y
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp.pos small),add_zero,Nat.mod_mod]
      exact f _ hs
    · exact f x m
  · by_contra! h
    have sub : range p ⊆ (insert y s.2).image (· % p) := by
      intro r hr
      obtain ⟨x,hx,e⟩ := h r (mem_range.mp hr)
      exact mem_image.mpr ⟨x,hx,e⟩
    have b := ((card_le_card sub).trans card_image_le).trans (card_insert_le _ _)
    rw [card_range] at b
    exact small b

theorem offsets : ∃ g, GreedyOffsets g := by
  let g := fun n => (build n).1
  have spec (n : ℕ) : (build n).1 ∈ (build n).2 ∧ Admissible (build n).2 ∧
      (build n).2 = (range (n+1)).image g := by
    induction n with
    | zero =>
      refine ⟨by simp [build],fun p hp => ⟨1,hp.one_lt,?_⟩,by simp [g,build]⟩
      intro x hx
      simp [build] at hx
      simp [hx]
    | succ n ih =>
      have m := Nat.sInf_mem (extend _ ih.1 ih.2.1)
      refine ⟨mem_insert_self _ _,m.2,?_⟩
      rw [range_add_one,image_insert,← ih.2.2]
      rfl
  refine ⟨g,rfl,fun n => ?_⟩
  rw [← (spec n).2.2]
  have e := extend _ (spec n).1 (spec n).2.1
  exact ⟨Nat.sInf_mem e,fun _ h => Nat.sInf_le (s := cand (build n)) h⟩

theorem weight (g : ℕ → ℕ) (hg : GreedyOffsets g) :
    ∃ K : ℝ, 0 < K ∧ HasSum (fun i : ℕ => exp (-(g i : ℝ)/K)) (exp (2/K)) := by
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun n => (hg.2 n).1.1
  let a := 1/(4*((g 1:ℝ)+2))
  have pa : 0 < a := by unfold a;positivity
  have ua : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (g 1)]
  let f := fun (i : ℕ) (t : ℝ) => exp (-((g i:ℝ)+2)*t)
  let F := fun t => ∑' i, f i t
  have dom (u : ℝ) (hu : 0 < u) : Summable (fun i : ℕ => exp (-u)^i) :=
    summable_geometric_of_lt_one (exp_pos _).le (by rw [exp_lt_one_iff];linarith)
  have cmp (i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a 1) : ‖f i t‖ ≤ exp (-a)^i := by
    unfold f
    rw [Real.norm_of_nonneg (exp_pos _).le,← exp_nat_mul,exp_le_exp]
    have hi : (i:ℝ) ≤ g i := by exact_mod_cast (show i ≤ g i from mono.id_le i)
    nlinarith [ht.1, mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sub_nonneg.mpr ht.1)]
  have cont : ContinuousOn F (Set.Icc a 1) :=
    continuousOn_tsum (f := f) (fun i => by unfold f;fun_prop) (dom _ pa) cmp
  have sm (t : ℝ) (ht : t ∈ Set.Icc a 1) : Summable (fun i => f i t) :=
    (dom _ pa).of_norm_bounded (fun i => cmp i t ht)
  have hi : 1 ≤ F a := by
    have l := (sm a ⟨le_rfl,ua⟩).sum_le_tsum (range 2) (fun i _ => (exp_pos _).le)
    rw [sum_range_succ,sum_range_one] at l
    apply le_trans _ l
    have p : ((g 1:ℝ)+2)*a = 1/4 := by unfold a;field_simp
    have t : (g 0:ℝ) ≤ g 1 := by exact_mod_cast mono.monotone (show 0 ≤ 1 by decide)
    nlinarith [add_one_le_exp (-((g 0:ℝ)+2)*a),add_one_le_exp (-((g 1:ℝ)+2)*a)]
  have lo : F 1 ≤ 1 := by
    have lt : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
    have hs := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have b := hs.mul_left (1/2:ℝ)
    have e : (1/2:ℝ)*(1-1/2)⁻¹ = 1 := by norm_num
    rw [e] at b
    apply hasSum_le _ (sm 1 ⟨ua,le_rfl⟩).hasSum b
    intro i
    calc
      f i 1 ≤ exp (-1) * exp (-1)^i := by
        unfold f
        rw [← exp_nat_mul,← exp_add,exp_le_exp]
        have hi : (i:ℝ) ≤ g i := by exact_mod_cast (show i ≤ g i from mono.id_le i)
        linarith
      _ ≤ (1/2:ℝ)*(1/2:ℝ)^i := by gcongr
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' ua cont ⟨lo,hi⟩
  have pt := pa.trans_le ht.1
  refine ⟨t⁻¹,by positivity,?_⟩
  have s : HasSum (fun i => f i t) 1 := eq ▸ (show HasSum (fun i => f i t) (F t) from (sm t ht).hasSum)
  have h := s.mul_right (exp (2*t))
  have z : (fun i => f i t * exp (2*t)) = (fun i => exp (-(g i:ℝ)/t⁻¹)) := by
    funext i
    dsimp [f]
    rw [← exp_add,div_inv_eq_mul]
    ring_nf
  rw [z,one_mul] at h
  simpa only [div_inv_eq_mul] using h

abbrev Tail (P : ℕ) := {p : ℕ // p.Prime ∧ P ≤ p}

def witness (n P : ℕ) : Prop := 5 ≤ P ∧ P.Prime ∧
  ∃ S : Finset (Tail P), eulerFactor n (P-2) < ∏ p ∈ S, eulerFactor n p

theorem finite_test (n P : ℕ) (hn : 0 < n) : RoundingFails n P ↔ witness n P := by
  let f := fun p : Tail P => eulerFactor n p
  have low (p : Tail P) : (2:ℝ) ≤ (p.val:ℝ)^(2*n) := by
    have h : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.1.two_le
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have pos (p : Tail P) : 1 ≤ f p := by
    dsimp [f,eulerFactor]
    rw [le_div_iff₀ (by linarith [low p])]
    linarith
  constructor
  · rintro ⟨a,hp,c,hc,lt⟩
    change Tendsto (fun s : Finset (Tail P) => ∏ p ∈ s, f p) atTop (nhds c) at hc
    exact ⟨a,hp,((tendsto_order.mp hc).1 _ lt).exists⟩
  rintro ⟨a,hp,S,hS⟩
  have sm : Summable (fun p : Tail P => f p - 1) := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2*n by omega)).comp_injective
      (show Function.Injective (fun p : Tail P => p.val) from Subtype.val_injective)
    apply (h.mul_left (4:ℝ)).of_norm_bounded
    intro p
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (pos p))]
    change eulerFactor n p - 1 ≤ 4 * (1 / (p.val:ℝ)^(2*n))
    unfold eulerFactor
    have e := low p
    generalize (p.val:ℝ)^(2*n) = z at e ⊢
    have z1 : 0 < z-1 := by linarith
    have z2 : 0 < z := by linarith
    field_simp
    linarith
  have mf : Multipliable f := by
    simpa only [add_comm (1:ℝ),sub_add_cancel] using Real.multipliable_one_add_of_summable sm
  refine ⟨a,hp,∏' p, f p,mf.hasProd,lt_of_lt_of_le hS ?_⟩
  have hc : Tendsto (fun s : Finset (Tail P) => ∏ p ∈ s, f p) atTop (nhds (∏' p, f p)) :=
    mf.hasProd
  apply ge_of_tendsto hc
  filter_upwards [eventually_ge_atTop S] with T ht
  exact prod_le_prod_of_subset_of_one_le ht (fun p _ => zero_le_one.trans (pos p))
    (fun p _ _ => pos p)

end
end PrimeOffsets

open Finset OMA.S_oeis_a217552_c2 Filter Real
open scoped Classical
noncomputable section
namespace PrimeOffsets

/-! ## Extremal property of the greedy offsets -/

def W (K : ℝ) (h : ℕ) : ℝ := exp (-((h:ℝ)+2)/K)

lemma wpos (K : ℝ) (h : ℕ) : 0 < W K h := exp_pos _

lemma normalise {g : ℕ → ℕ} {K : ℝ}
    (hs : HasSum (fun i => exp (-(g i : ℝ)/K)) (exp (2/K))) :
    HasSum (fun i => W K (g i)) 1 := by
  have h := hs.mul_left (exp (-(2:ℝ)/K))
  rw [← exp_add, show -(2:ℝ)/K + 2/K = 0 by ring, exp_zero] at h
  convert! h using 1
  funext i
  rw [W,← exp_add]
  congr 1
  ring

lemma prefixAdm {g : ℕ → ℕ} (hg : GreedyOffsets g) (i : ℕ) :
    Admissible ((range (i+1)).image g) := by
  cases i with
  | zero =>
    intro p hp
    refine ⟨1,hp.one_lt,?_⟩
    simp [hg.1]
  | succ j =>
    rw [range_add_one,image_insert]
    exact (hg.2 j).1.2

lemma mono_g {g : ℕ → ℕ} (hg : GreedyOffsets g) : StrictMono g :=
  strictMono_nat_of_lt_succ fun i => (hg.2 i).1.1

lemma adm_sub {s t : Finset ℕ} (hs : Admissible s) (ht : t ⊆ s) : Admissible t := by
  intro p hp
  obtain ⟨r,hr,h⟩ := hs p hp
  exact ⟨r,hr,fun x hx => h x (ht hx)⟩

private lemma adm_even {s : Finset ℕ} (hs : Admissible s) (hz : 0 ∈ s) {x : ℕ}
    (hx : x ∈ s) : x % 2 = 0 := by
  obtain ⟨r,hr,h⟩ := hs 2 Nat.prime_two
  have h0 := h 0 hz
  have h1 := h x hx
  omega

lemma miss_residue {c p r : ℕ} (hp : 0 < p) (hr : r < p) :
    ∃ b < p, ∀ x : ℕ, x % p = b → (x+c) % p = r := by
  refine ⟨(r + (p - c % p)) % p,Nat.mod_lt _ hp,?_⟩
  intro x h
  rw [Nat.add_mod, h, Nat.mod_add_mod, add_assoc,
    Nat.sub_add_cancel (Nat.mod_lt c hp).le, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

lemma shiftedAdm {s : Finset ℕ} (hs : Admissible s) {c : ℕ}
    (hc : ∀ x ∈ s, c ≤ x) : Admissible (s.image (· - c)) := by
  intro p hp
  obtain ⟨r,hr,h⟩ := hs p hp
  obtain ⟨b,hb,e⟩ := miss_residue (c := c) hp.pos hr
  refine ⟨b,hb,?_⟩
  intro y hy eq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hh := e _ eq
  rw [Nat.sub_add_cancel (hc x hx)] at hh
  exact h x hx hh

lemma sub_inj {s : Finset ℕ} {c : ℕ} (hc : ∀ x ∈ s, c ≤ x) :
    Set.InjOn (fun x : ℕ => x - c) ↑s := by
  intro x hx y hy he
  have := hc x hx
  have := hc y hy
  dsimp at he
  omega

private lemma after_shift {K : ℝ} {B : ℕ}
    (ih : ∀ t : Finset ℕ, Admissible t → (∀ y ∈ t, y < B) → ∑ y ∈ t, W K y ≤ 1)
    {s : Finset ℕ} (hs : Admissible s) {c : ℕ} (lo : ∀ x ∈ s, c ≤ x)
    (hi : ∀ x ∈ s, x < B + c) :
    ∑ x ∈ s, W K x ≤ exp (-(c:ℝ)/K) := by
  have hb := ih _ (shiftedAdm hs lo) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := hi x hx
    have := lo x hx
    omega)
  rw [sum_image (sub_inj lo)] at hb
  calc
    _ = exp (-(c:ℝ)/K) * ∑ x ∈ s, W K (x-c) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      unfold W
      rw [← exp_add,Nat.cast_sub (lo x hx)]
      congr 1
      ring
    _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le hb

private lemma small_members {g : ℕ → ℕ} (hg : GreedyOffsets g)
    {s : Finset ℕ} (hs : Admissible s) {x : ℕ} (hx : x ∈ s) (i : ℕ)
    (inc : ∀ j < i, g j ∈ s) (lt : x < g i) : x ∈ (range i).image g := by
  induction i with
  | zero => rw [hg.1] at lt; omega
  | succ i ih =>
    rcases lt_trichotomy x (g i) with h|h|h
    · rw [range_add_one,image_insert]
      exact mem_insert_of_mem (ih (fun j hj => inc j (by omega)) h)
    · exact mem_image.mpr ⟨i,mem_range.mpr (by omega),h.symm⟩
    · apply False.elim
      apply lt.not_ge
      refine (hg.2 i).2 ⟨h,adm_sub hs ?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact inc _ (mem_range.mp hj)


/-- In an admissible pattern, the tail after the first omitted greedy
offset starts at least two places later. Its entire discounted sum is
therefore bounded by the weight of the omitted offset. -/
theorem maximal {K : ℝ} (hK : 0 < K) {g : ℕ → ℕ} (hg : GreedyOffsets g)
    (hw : HasSum (fun i => W K (g i)) 1) {s : Finset ℕ} (hs : Admissible s) :
    ∑ x ∈ s, W K x ≤ 1 := by
  suffices aux : ∀ B : ℕ, ∀ t : Finset ℕ, Admissible t → (∀ y ∈ t, y < B) →
      ∑ y ∈ t, W K y ≤ 1 from
    aux (s.sup id + 1) s hs (fun x hx => Nat.lt_succ_of_le (le_sup (f := id) hx))
  intro B
  induction B with
  | zero =>
    intro t _ h
    have ht : t = ∅ := eq_empty_of_forall_notMem (fun y hy => Nat.not_lt_zero _ (h y hy))
    simp [ht]
  | succ B ih =>
    intro t ht hu
    by_cases hz : 0 ∈ t
    case neg =>
      have lo : ∀ y ∈ t, 1 ≤ y := fun y hy => Nat.one_le_iff_ne_zero.mpr
        (by rintro rfl; exact hz hy)
      exact (after_shift ih ht lo hu).trans (exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hK.le))
    have gm := mono_g hg
    have miss : ∃ i, g i ∉ t := by
      refine ⟨B+1,fun he => ?_⟩
      exact (hu _ he).not_ge (gm.id_le _)
    let i := Nat.find miss
    have hi : g i ∉ t := Nat.find_spec miss
    have inc : ∀ j < i, g j ∈ t := fun _ hj => not_not.mp (Nat.find_min miss hj)
    have ge : g i % 2 = 0 := adm_even (prefixAdm hg i)
      (mem_image.mpr ⟨0,mem_range.mpr (by omega),hg.1⟩)
      (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    have sub : t.filter (· < g i) ⊆ (range i).image g := by
      intro x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      exact small_members hg ht hx i inc hl
    have old := sum_le_sum_of_subset_of_nonneg (f := W K) sub
      (fun x _ _ => (wpos _ x).le)
    rw [sum_image gm.injective.injOn] at old
    have tail : ∑ y ∈ t with ¬y < g i, W K y ≤ W K (g i) := by
      unfold W
      rw [show (g i:ℝ) + 2 = ((g i + 2 : ℕ) : ℝ) by push_cast; rfl]
      refine after_shift ih (adm_sub ht (filter_subset _ _)) ?_ ?_
      · intro x hx
        obtain ⟨hx,hl⟩ := mem_filter.mp hx
        have e := adm_even ht hz hx
        have ne : x ≠ g i := by rintro rfl; exact hi hx
        omega
      · intro x hx
        have := hu x (mem_filter.mp hx).1
        omega
    have ub := hw.summable.sum_le_tsum (range (i+1)) (fun _ _ => (wpos _ _).le)
    rw [hw.tsum_eq,sum_range_succ] at ub
    rw [← sum_filter_add_sum_filter_not t (· < g i)]
    exact (add_le_add old tail).trans ub

end PrimeOffsets
end

open Finset OMA.S_oeis_a217552_c2 Filter Real
open scoped Classical
noncomputable section
namespace PrimeOffsets

/-! ## Linear bounds for the Euler product test -/

def mass (n P : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ q ∈ s, (((P-2 : ℕ) : ℝ) / q) ^ (2*n)

def above (P : ℕ) (s : Finset ℕ) := ∀ q ∈ s, q.Prime ∧ P ≤ q

private def F (x : ℝ) := (1+x)/(1-x)

private lemma F_mono {x y : ℝ} (h : x ≤ y) (hy : y < 1) : F x ≤ F y := by
  unfold F
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma F_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y < 1) :
    F x * F y ≤ F (x+y) := by
  unfold F
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]

private lemma prod_upper (s : Finset ℕ) (t : ℕ → ℝ) (ht : ∀ q, 0 ≤ t q)
    (h : ∑ q ∈ s, t q < 1) :
    ∏ q ∈ s, F (t q) ≤ F (∑ q ∈ s, t q) := by
  induction s using Finset.induction_on with
  | empty => simp [F]
  | @insert x s hx ih =>
    rw [sum_insert hx] at h
    rw [prod_insert hx,sum_insert hx]
    have ht' := ht x
    have hs : 0 ≤ ∑ q ∈ s, t q := sum_nonneg (fun q _ => ht q)
    have hF : 0 ≤ F (t x) := div_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left (ih (by linarith)) hF).trans (F_mul ht' hs h)

private lemma prod_lower (s : Finset ℕ) (t : ℕ → ℝ) (ht : ∀ q, 0 ≤ t q)
    (h : ∀ q ∈ s, t q < 1) :
    1 + 2 * ∑ q ∈ s, t q ≤ ∏ q ∈ s, F (t q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have ht' := ht x
    have hs : 0 ≤ ∑ q ∈ s, t q := sum_nonneg (fun q _ => ht q)
    have hF : 1 + 2 * t x ≤ F (t x) := by
      unfold F
      rw [le_div_iff₀ (sub_pos.mpr (h x (mem_insert_self _ _)))]
      nlinarith
    refine le_trans ?_ (mul_le_mul hF (ih (fun y hy => h y (mem_insert_of_mem hy)))
      (by linarith) (by linarith))
    nlinarith [mul_nonneg ht' hs]

private def tiny (n q : ℕ) : ℝ := 1 / (q : ℝ)^(2*n)

private lemma tiny_small {n q : ℕ} (hn : 0 < n) (hq : 1 < q) : tiny n q < 1 := by
  have h1 : (1:ℝ) < q := by exact_mod_cast hq
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ h1 (by omega))

private lemma asF {n q : ℕ} (hn : 0 < n) (hq : 1 < q) : eulerFactor n q = F (tiny n q) := by
  unfold eulerFactor F tiny
  have a : (1:ℝ) < (q:ℝ)^(2*n) := one_lt_pow₀ (by exact_mod_cast hq) (by omega)
  have hx : (0:ℝ) < (q:ℝ)^(2*n) := by linarith
  have h1 : (0:ℝ) < 1 - 1 / (q:ℝ)^(2*n) := sub_pos.mpr (tiny_small hn hq)
  rw [div_eq_div_iff (by linarith) h1.ne']
  field_simp

private lemma mass_eq (n P : ℕ) (s : Finset ℕ) :
    mass n P s = ((P-2 : ℕ):ℝ)^(2*n) * ∑ q ∈ s, tiny n q := by
  unfold mass tiny
  simp only [mul_sum,div_pow,mul_one_div]

/-- Failure forces normalized mass strictly greater than one on a finite set. -/
theorem necessary {n P : ℕ} (hn : 0 < n) (w : witness n P) :
    ∃ s, above P s ∧ 1 < mass n P s := by
  obtain ⟨hp,_,t,ht⟩ := w
  let s : Finset ℕ := t.image Subtype.val
  have hs : above P s := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    exact x.property
  refine ⟨s,hs,?_⟩
  have hh : eulerFactor n (P-2) < ∏ q ∈ s, F (tiny n q) := by
    unfold s
    rw [prod_image Subtype.val_injective.injOn]
    refine ht.trans_eq (prod_congr rfl ?_)
    exact fun q _ => asF hn q.property.1.one_lt
  by_contra! h
  rw [mass_eq,mul_comm] at h
  have hb : 1 < P-2 := by omega
  have hu : ∑ q ∈ s, tiny n q ≤ tiny n (P-2) := by
    unfold tiny
    exact (le_div_iff₀ (by positivity)).mpr h
  rw [asF hn hb] at hh
  have htiny := tiny_small hn hb
  exact hh.not_ge ((prod_upper s _ (fun _ => by unfold tiny; positivity)
    (hu.trans_lt htiny)).trans (F_mono hu htiny))

/-- Conversely, a small explicit excess over one suffices. -/
theorem sufficient {n P : ℕ} (hn : 0 < n) (hp : 5 ≤ P) (pp : P.Prime)
    {s : Finset ℕ} (hs : above P s)
    (large : 1 + 1 / (((P-2 : ℕ) : ℝ) - 1) < mass n P s) :
    witness n P := by
  let b : ℝ := ((P-2 : ℕ) : ℝ)
  have hb : 1 < b := by unfold b; exact_mod_cast (show 1 < P-2 by omega)
  have hu : b ≤ b^(2*n) := le_self_pow₀ hb.le (by omega)
  have hpw : 1 < b^(2*n) := hb.trans_le hu
  have he : 1 / (b^(2*n) - 1) < ∑ q ∈ s, tiny n q := by
    have a := one_div_le_one_div_of_le (sub_pos.mpr hb) (sub_le_sub_right hu 1)
    rw [mass_eq] at large
    have h : 1 + 1 / (b^(2*n)-1) < b^(2*n) * ∑ q ∈ s, tiny n q :=
      (add_le_add_right a 1).trans_lt large
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ b^(2*n))
    refine lt_of_eq_of_lt ?_ h
    have := sub_pos.mpr hpw
    field_simp
    ring
  have low := prod_lower s (tiny n) (fun _ => by unfold tiny; positivity)
    (fun q hq => tiny_small hn (hs q hq).1.one_lt)
  have final : eulerFactor n (P-2) < ∏ q ∈ s, F (tiny n q) := by
    apply lt_of_lt_of_le _ low
    change (b^(2*n)+1)/(b^(2*n)-1) < _
    have e : (b^(2*n)+1)/(b^(2*n)-1) = 1+2*(1/(b^(2*n)-1)) := by
      have := sub_pos.mpr hpw
      field_simp
      ring
    rw [e]
    linarith
  let cast : {q // q ∈ s} → Tail P := fun q => ⟨q.val,hs q q.property⟩
  have hi : Function.Injective cast := fun _ _ e => Subtype.ext (congrArg (fun t : Tail P => t.val) e)
  refine ⟨hp,pp,s.attach.image cast,?_⟩
  rw [prod_image hi.injOn]
  apply lt_of_lt_of_eq final
  rw [← prod_attach]
  apply prod_congr rfl
  intro q _
  exact (asF hn (hs q q.property).1.one_lt).symm

end PrimeOffsets
end

open Finset OMA.S_oeis_a217552_c2 Filter Real
open scoped Classical
noncomputable section
namespace PrimeOffsets

/-! ## Existence of the first failure for each positive n -/

/-- A uniform bound on the prime counts of all dyadic intervals would
make the prime reciprocals summable. -/
private lemma dense_interval (C : ℕ) :
    ∃ (k : ℕ) (s : Finset ℕ), C < s.card ∧
      ∀ q ∈ s, q.Prime ∧ 2^k ≤ q ∧ q < 2^(k+1) := by
  by_contra! bad
  apply Nat.Primes.not_summable_one_div
  have sm := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  refine summable_of_sum_le (c := (C:ℝ) * ∑' k : ℕ, (1/2:ℝ)^k)
    (fun _ => by dsimp; positivity) ?_
  intro v
  let s : Finset ℕ := v.image (fun q : Nat.Primes => q.val)
  let f := Nat.log 2
  have eq : ∑ q ∈ v, (1:ℝ) / (q.val:ℝ) = ∑ q ∈ s, (1:ℝ) / (q:ℝ) := by
    unfold s
    have hv : Function.Injective (fun q : Nat.Primes => q.val) := fun _ _ h => Subtype.ext h
    rw [sum_image hv.injOn]
  rw [eq, ← sum_fiberwise_of_maps_to (t := s.image f) (g := f)
    (fun i h => mem_image_of_mem _ h)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sm.sum_le_tsum (s.image f)
    (fun _ _ => by positivity)) (Nat.cast_nonneg C))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  let t := s.filter fun q => f q = k
  have ht : ∀ q ∈ t, q.Prime ∧ 2^k ≤ q ∧ q < 2^(k+1) := by
    intro q hq
    obtain ⟨hu,he⟩ := mem_filter.mp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    rw [← he]
    exact ⟨x.property,Nat.pow_log_le_self 2 x.property.ne_zero,
      Nat.lt_pow_succ_log_self (by decide) _⟩
  have hc : t.card ≤ C := by
    by_contra! h
    obtain ⟨q,hq,hbad⟩ := bad k t h
    exact (ht q hq).2.2.not_ge (hbad (ht q hq).1 (ht q hq).2.1)
  calc
    _ ≤ ∑ _q ∈ t, (1/2:ℝ)^k := by
      apply sum_le_sum
      intro q hq
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (ht _ hq).2.1)
    _ = (t.card:ℝ) * (1/2:ℝ)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem exists_failure {n : ℕ} (hn : 0 < n) : ∃ P, witness n P := by
  obtain ⟨k,s,hcount,hs⟩ := dense_interval (2*4^(2*n)+8)
  have ne : s.Nonempty := card_pos.mp (by omega)
  let P := s.min' ne
  have pm : P ∈ s := min'_mem _ ne
  have sub : s ⊆ range (2^(k+1)) := fun q hq => mem_range.mpr (hs _ hq).2.2
  have ht := card_le_card sub
  rw [card_range,pow_succ] at ht
  have hP := (hs P pm).2.1
  have hp : 5 ≤ P := by omega
  refine ⟨P,sufficient hn hp (hs _ pm).1 (s := s)
    (fun q hq => ⟨(hs _ hq).1,min'_le _ _ hq⟩) ?_⟩
  have hb : (2:ℝ) ≤ ((P-2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ P-2 by omega)
  calc
    _ ≤ 2 := by
      have hd := one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num)
        (show (1:ℝ) ≤ ((P-2:ℕ):ℝ)-1 by linarith)
      linarith
    _ < (s.card:ℝ) * (1/4:ℝ)^(2*n) := by
      rw [one_div_pow,mul_one_div,lt_div_iff₀ (by positivity)]
      exact_mod_cast (show 2*4^(2*n) < s.card by omega)
    _ = ∑ _q ∈ s, (1/4:ℝ)^(2*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ mass n P s := by
      apply sum_le_sum
      intro q hq
      have hq1 := (hs q hq).2.2
      rw [pow_succ] at hq1
      have hq0 := (hs q hq).1.pos
      apply pow_le_pow_left₀ (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul]
      exact_mod_cast (show q ≤ (P-2)*4 by omega)

end PrimeOffsets
end

open Finset OMA.S_oeis_a217552_c2 Filter Real
open scoped Classical
noncomputable section
namespace PrimeOffsets

/-! ## Uniform estimates for rescaled offsets -/

def R (n P x : ℕ) : ℝ := (((P-2 : ℕ):ℝ) / ((P:ℝ)+x))^(2*n)

lemma mass_offsets {n P : ℕ} {s : Finset ℕ} (hs : above P s) :
    mass n P s = ∑ x ∈ s.image (· - P), R n P x := by
  have h : ∀ q ∈ s, P ≤ q := fun _ hq => (hs _ hq).2
  rw [sum_image (sub_inj h)]
  apply sum_congr rfl
  intro q hq
  unfold R
  rw [Nat.cast_sub (h _ hq),add_sub_cancel]

lemma offset_mass (n P : ℕ) (s : Finset ℕ) :
    mass n P (s.image (P + ·)) = ∑ x ∈ s, R n P x := by
  unfold mass
  rw [sum_image (show Function.Injective (P + ·) from fun _ _ h => Nat.add_left_cancel h).injOn]
  simp only [R,Nat.cast_add]

/-- Offsets from primes in a fixed window are admissible as soon as
their base prime exceeds the length of the window. -/
lemma window_adm {P L : ℕ} (hl : L < P) {s : Finset ℕ}
    (hs : ∀ x ∈ s, (P+x).Prime) :
    Admissible (s.filter (· < L)) := by
  intro p hp
  by_cases h : p < P
  · obtain ⟨r,hr,e⟩ := miss_residue (c := P) hp.pos hp.pos
    refine ⟨r,hr,?_⟩
    intro x hx he
    have d := Nat.dvd_of_mod_eq_zero (e _ he)
    rw [add_comm] at d
    rcases (Nat.dvd_prime (hs _ (mem_filter.mp hx).1)).mp d with w | w
    · exact hp.ne_one w
    · omega
  refine ⟨L,by omega,?_⟩
  intro x hx he
  obtain ⟨hx,hxL⟩ := mem_filter.mp hx
  rw [Nat.mod_eq_of_lt (by omega : x < p)] at he
  omega

private lemma tail_sq (s : Finset ℕ) {L : ℕ} (h : ∀ x ∈ s, L ≤ x) :
    ∑ x ∈ s, (1:ℝ) / ((x:ℝ)+2)^2 ≤ 1 / ((L:ℝ)+1) := by
  let N := L + s.sup id + 1
  have hN : L ≤ N := by unfold N; omega
  have sub : s ⊆ Ico L N := by
    intro x hx
    have hi : x ≤ s.sup id := le_sup (f := id) hx
    exact mem_Ico.mpr ⟨h x hx, by unfold N; omega⟩
  let f := fun x : ℕ => -(1/((x:ℝ)+1))
  calc
    _ ≤ ∑ x ∈ Ico L N, (1:ℝ) / ((x:ℝ)+2)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ Ico L N, (f (x+1) - f x) := by
      apply sum_le_sum
      intro x _
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one, show (x:ℝ)+1+1 = x+2 by ring]
      field_simp
      linarith
    _ = f N - f L := sum_Ico_sub f hN
    _ ≤ _ := by
      dsimp [f]
      linarith [show (0:ℝ) ≤ 1/((N:ℝ)+1) by positivity]

private lemma bern_bound {b y : ℝ} (hb : 0 < b) (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    (b/(b+y))^(2*n) ≤ (b/n)^2 * (1/y^2) := by
  have e : b/(b+y) = 1/(1+y/b) := by field_simp
  have h : (n:ℝ)*(y/b) ≤ (1+y/b)^n :=
    le_trans (by linarith : (n:ℝ)*(y/b) ≤ 1+(n:ℝ)*(y/b))
      (one_add_mul_le_pow (by linarith [show 0 < y/b by positivity]) n)
  rw [e,show 2*n = n*2 by omega,pow_mul,one_div_pow]
  calc
    _ ≤ (1 / ((n:ℝ)*(y/b)))^2 :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) h) _
    _ = _ := by field_simp

lemma tail_bound {n P L : ℕ} (hn : 0 < n) (hp : 5 ≤ P) {C : ℝ}
    (hb : ((P-2:ℕ):ℝ) ≤ C*n) (s : Finset ℕ) (hl : ∀ x ∈ s, L ≤ x) :
    ∑ x ∈ s, R n P x ≤ C^2 / ((L:ℝ)+1) := by
  have hb0 : 0 < ((P-2:ℕ):ℝ) := by exact_mod_cast (show 0 < P-2 by omega)
  have hdiv : ((P-2:ℕ):ℝ)/n ≤ C := (div_le_iff₀ (by positivity)).mpr hb
  calc
    _ ≤ ∑ x ∈ s, C^2 * (1 / ((x:ℝ)+2)^2) := by
      apply sum_le_sum
      intro x _
      have e : (P:ℝ)+x = ((P-2:ℕ):ℝ) + ((x:ℝ)+2) := by
        rw [Nat.cast_sub (by omega), Nat.cast_two]
        ring
      rw [R,e]
      refine (bern_bound hb0 (by positivity) hn).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (tail_sq s hl) (by positivity)


lemma exp_upper {n P x : ℕ} (hp : 5 ≤ P) {a : ℝ} (ha : 0 < a)
    (hc : (P:ℝ)+x ≤ 2*n*a) :
    R n P x ≤ W a x := by
  have hv : 0 < (P:ℝ)+x := by positivity
  let d := -((x:ℝ)+2) / ((P:ℝ)+x)
  have h : ((P-2:ℕ):ℝ) / ((P:ℝ)+x) ≤ exp d := by
    apply le_trans _ (add_one_le_exp d)
    dsimp [d]
    rw [Nat.cast_sub (by omega), Nat.cast_two]
    field_simp
    linarith
  refine (pow_le_pow_left₀ (by positivity) h (2*n)).trans ?_
  rw [← exp_nat_mul,W,exp_le_exp,Nat.cast_mul,Nat.cast_two]
  dsimp [d]
  rw [← mul_div_assoc, div_le_div_iff₀ hv ha]
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (x:ℝ)+2 by positivity)]

lemma exp_lower {n P x : ℕ} (hp : 5 ≤ P) {u : ℝ} (hu : 0 < u)
    (hc : 2*(n:ℝ)*u ≤ ((P-2:ℕ):ℝ)) :
    W u x ≤ R n P x := by
  have hb : 0 < ((P-2:ℕ):ℝ) := by exact_mod_cast (show 0 < P-2 by omega)
  let d := ((x:ℝ)+2) / ((P-2:ℕ):ℝ)
  have h : exp (-d) ≤ ((P-2:ℕ):ℝ) / ((P:ℝ)+x) := by
    rw [exp_neg, inv_eq_one_div]
    have h1 : ((P:ℝ)+x) / ((P-2:ℕ):ℝ) ≤ exp d := by
      apply le_trans _ (add_one_le_exp d)
      dsimp [d]
      field_simp
      rw [Nat.cast_sub (by omega), Nat.cast_two]
      linarith
    rw [div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
    exact (div_le_iff₀ hb).mp h1
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h (2*n))
  rw [← exp_nat_mul,W,exp_le_exp,Nat.cast_mul,Nat.cast_two]
  dsimp [d]
  rw [← neg_div,← mul_div_assoc,div_le_div_iff₀ hu hb]
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (x:ℝ)+2 by positivity)]

lemma weight_cmp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℕ) :
    W a x ≤ exp (2/b-2/a) * W b x := by
  have hb := ha.trans_le hab
  unfold W
  rw [← exp_add,exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α:=ℝ) x)]

end PrimeOffsets
end

open Finset OMA.S_oeis_a217552_c2 Filter Real
open scoped Classical
noncomputable section
namespace PrimeOffsets

/-! ## No early failures below the proposed scale -/

theorem no_early {g : ℕ → ℕ} {K : ℝ} (hg : GreedyOffsets g) (hK : 0 < K)
    (hw : HasSum (fun i => W K (g i)) 1) {r : ℝ} (hr : r < K) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (P:ℝ) ≤ 2*n*r → ¬witness n P := by
  by_cases pos : 0 < r
  case neg =>
    filter_upwards with n P hp w
    have h1 : (5:ℝ) ≤ P := by exact_mod_cast w.1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2*n by positivity) (le_of_not_gt pos)
    linarith
  obtain ⟨a,hra,hak⟩ := exists_between hr
  have ha := pos.trans hra
  let ρ := exp (2/K-2/a)
  have hρ : ρ < 1 := exp_lt_one_iff.mpr (sub_neg.mpr
    (div_lt_div_of_pos_left (by norm_num) ha hak))
  obtain ⟨L,hL⟩ := exists_nat_gt ((2*r)^2 / (1-ρ))
  have hm : (2*r)^2 / ((L:ℝ)+1) < 1-ρ :=
    (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ (by linarith : 0 < 1-ρ)).mp hL
      linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)/(2*(a-r)))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop L,
    eventually_ge_atTop N] with n hn hl hn'
  intro P hp w
  have hP := w.1
  obtain ⟨s,hs,hh⟩ := necessary hn w
  let t := s.image (· - P)
  rw [mass_offsets hs] at hh
  have hb : ((P-2:ℕ):ℝ) ≤ P := by exact_mod_cast Nat.sub_le P 2
  by_cases small : P ≤ L
  · have hh' := tail_bound hn hP (C := 1) (L := 0)
      (by rw [one_mul]; exact hb.trans (by exact_mod_cast small.trans hl)) t
      (fun _ _ => Nat.zero_le _)
    norm_num at hh'
    exact hh.not_ge hh'
  have hprime : ∀ x ∈ t, (P+x).Prime := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    rw [Nat.add_sub_of_le (hs _ hq).2]
    exact (hs _ hq).1
  have he := maximal hK hg hw (window_adm (lt_of_not_ge small) hprime)
  have hu : (L:ℝ) ≤ 2*n*(a-r) := by
    have hn'' := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn')
    have := (div_lt_iff₀ (by linarith : 0 < 2*(a-r))).mp hn''
    linarith
  have head : ∑ x ∈ t with x < L, R n P x ≤ ρ := by
    calc
      _ ≤ ∑ x ∈ t with x < L, ρ * W K x := by
        apply sum_le_sum
        intro x hx
        have hx' : (x:ℝ) < L := by exact_mod_cast (mem_filter.mp hx).2
        exact (exp_upper hP ha (by linarith)).trans (weight_cmp ha hak.le x)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (exp_pos _).le he
  have tail := tail_bound hn hP (C := 2*r) (L := L) (by linarith)
    (t.filter fun x => ¬ x < L) (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
  have e := sum_filter_add_sum_filter_not t (· < L) (R n P)
  change 1 < ∑ x ∈ t, R n P x at hh
  linarith

end PrimeOffsets
end

open Finset OMA.S_oeis_a217552_c2 Filter Real
open scoped Classical
noncomputable section
namespace PrimeOffsets

/-! ## Realizing finite patterns above the proposed scale -/

private lemma large_prefix {g : ℕ → ℕ} {K u : ℝ} (hg : GreedyOffsets g)
    (hK : 0 < K) (hw : HasSum (fun i => W K (g i)) 1) (hu : K < u) :
    ∃ s : Finset ℕ, 0 ∈ s ∧ Admissible s ∧ 1 < ∑ x ∈ s, W u x := by
  let ρ := exp (2/u-2/K)
  have hρ : ρ < 1 := exp_lt_one_iff.mpr (sub_neg.mpr
    (div_lt_div_of_pos_left (by norm_num) hK hu))
  obtain ⟨i,hi,hi'⟩ := ((hw.tendsto_sum_nat.eventually_const_lt hρ).and
    (eventually_gt_atTop 0)).exists
  refine ⟨(range i).image g,mem_image.mpr ⟨0,mem_range.mpr hi',hg.1⟩,?_,?_⟩
  · cases i with
    | zero => omega
    | succ j => exact prefixAdm hg j
  rw [sum_image (mono_g hg).injective.injOn]
  have h : ρ < ρ * ∑ j ∈ range i, W u (g j) := by
    rw [mul_sum]
    exact lt_of_lt_of_le hi (sum_le_sum (fun j _ => weight_cmp hK hu.le (g j)))
  by_contra! h'
  exact h.not_ge (mul_le_of_le_one_right (exp_pos _).le h')

theorem often_below {g : ℕ → ℕ} {K : ℝ} (hg : GreedyOffsets g) (hK : 0 < K)
    (hw : HasSum (fun i => W K (g i)) 1) (pt : PrimeTuples) {r : ℝ} (hr : K < r) :
    ∃ᶠ n : ℕ in atTop, ∃ P : ℕ, (P:ℝ) < 2*n*r ∧ witness n P := by
  obtain ⟨u,hku,hur⟩ := exists_between hr
  have hu := hK.trans hku
  obtain ⟨s,hz,hs,hbig⟩ := large_prefix hg hK hw hku
  let d := ∑ x ∈ s, W u x
  have hd : 0 < d-1 := sub_pos.mpr hbig
  obtain ⟨B,hB⟩ := exists_nat_gt (1/(d-1)+3)
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*u+2)/(2*(r-u)))
  apply frequently_atTop.mpr
  intro N
  let t := M+N+1
  obtain ⟨D,hD⟩ := exists_nat_gt ((t:ℝ)*(2*u)+2)
  obtain ⟨P,hpr,hp⟩ := (pt s hs).exists_gt (D+B+5)
  change ∀ x ∈ s, (P+x).Prime at hpr
  have hP : 5 ≤ P := by omega
  have pp : P.Prime := by simpa using hpr 0 hz
  have bw : ((P-2:ℕ):ℝ) = (P:ℝ)-2 := by rw [Nat.cast_sub (by omega),Nat.cast_two]
  let b : ℝ := ((P-2:ℕ):ℝ)
  have hb : 1 < b := by unfold b; exact_mod_cast (show 1 < P-2 by omega)
  have err : 1 + 1/(b-1) < d := by
    have hl := hB.trans_le (show (B:ℝ) ≤ P by exact_mod_cast (show B ≤ P by omega))
    have hl' : 1/(d-1) < b-1 := by unfold b; linarith
    linarith [(one_div_lt (by linarith : 0 < b-1) hd).mpr hl']
  let n := ⌊b/(2*u)⌋₊
  have th : t ≤ n := by
    have hl := hD.trans_le (show (D:ℝ) ≤ P by exact_mod_cast (show D ≤ P by omega))
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    unfold b
    linarith
  have hn : 0 < n := by unfold t at th; omega
  have lo : 2*(n:ℝ)*u ≤ b := by
    have h : (n:ℝ) ≤ b/(2*u) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
    linarith [(le_div_iff₀ (by positivity : 0 < 2*u)).mp h]
  have hi : (P:ℝ) < 2*n*r := by
    have hm := hM.trans_le (show (M:ℝ) ≤ n by
      exact_mod_cast (show M ≤ n by unfold t at th; omega))
    have a := (div_lt_iff₀ (by linarith : 0 < 2*(r-u))).mp hm
    have h : b/(2*u) < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have c := (div_lt_iff₀ (by positivity : 0 < 2*u)).mp h
    unfold b at c
    linarith
  refine ⟨n,by unfold t at th; omega,P,hi,sufficient hn hP pp (s := s.image (P + ·)) ?_ ?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨hpr x hx, by omega⟩
  · rw [offset_mass]
    exact err.trans_le (sum_le_sum (fun x _ => exp_lower hP hu lo))

end PrimeOffsets
end

open OMA.S_oeis_a217552_c2 PrimeOffsets Filter
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_oeis_a217552_c2.main := by
  obtain ⟨g,hg⟩ := offsets
  obtain ⟨K,hK,hs⟩ := weight g hg
  have hw := normalise hs
  let a := fun n => sInf {P : ℕ | witness n P}
  have least (n : ℕ) (hn : 0 < n) : IsLeast {P : ℕ | witness n P} (a n) := by
    obtain ⟨P,hp⟩ := exists_failure hn
    exact ⟨Nat.sInf_mem ⟨P,hp⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨a,g,K,?_,hg,hK,hs,?_⟩
  · intro n hn
    simp only [finite_test n _ hn]
    exact least n hn
  · intro pt
    apply le_antisymm
    · apply (liminf_le_iff (u := scaledFailure a) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)).mpr
      intro y hy
      obtain ⟨r,hr,ry⟩ := EReal.exists_between_coe_real hy
      have freq := often_below hg hK hw pt (EReal.coe_lt_coe_iff.mp hr)
      apply (freq.and_eventually (eventually_gt_atTop 0)).mono
      rintro n ⟨⟨P,lt,w⟩,hn⟩
      apply lt_trans _ ry
      apply EReal.coe_lt_coe_iff.mpr
      rw [div_lt_iff₀ (by positivity)]
      have h : (a n:ℝ) ≤ P := by exact_mod_cast (show a n ≤ P from (least n hn).2 w)
      nlinarith
    · apply (le_liminf_iff (u := scaledFailure a) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)).mpr
      intro y hy
      obtain ⟨r,yr,hr⟩ := EReal.exists_between_coe_real hy
      filter_upwards [eventually_gt_atTop 0,no_early hg hK hw
        (EReal.coe_lt_coe_iff.mp hr)] with n hn h
      apply yr.trans
      apply EReal.coe_lt_coe_iff.mpr
      rw [lt_div_iff₀ (by positivity)]
      by_contra! bad
      exact h (a n) (by linarith) (least n hn).1
