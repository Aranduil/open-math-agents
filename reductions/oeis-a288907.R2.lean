import OMAStatements.S_oeis_a288907

/-!
A288907: the two marginal gap laws need not be assumed separately.
Each consecutive prime pair has an integer gap. Counting it at the
other endpoint changes the test only if the ceilings of the logarithms
differ. Charge this to the increase of the ceiling, and telescope.
H1 (right void law) and H2 (joint void law) are open.
H3 is proved here. Inclusion-exclusion and transfer to the selected
prime subsequence are adapted from @Zihanbubu in #348408.
-/

namespace OMA.R_oeis_a288907_R2
open Finset OMA.S_oeis_a288907
open scoped Classical
noncomputable section
open Filter Topology

def H1 : Prop := Tendsto (fun N : ℕ =>
    (Nat.count (fun p : ℕ => p.Prime ∧ ¬ (∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p)) (N+1) : ℝ) /
      (Nat.primeCounting N : ℝ)) atTop (𝓝 (Real.exp (-1)))

def H2 : Prop := Tendsto (fun N : ℕ =>
    (Nat.count (fun p : ℕ => p.Prime ∧ ¬ (∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℝ) - q) < Real.log p) ∧ ¬ (∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p)) (N+1) : ℝ) /
      (Nat.primeCounting N : ℝ)) atTop (𝓝 (Real.exp (-1) ^ 2))

def H3 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    let L := fun p : ℕ => ∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℝ) - q) < Real.log p
    let R := fun p : ℕ => ∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p
    let A := Nat.count (fun p : ℕ => p.Prime ∧ ¬ L p) (N+1)
    let B := Nat.count (fun p : ℕ => p.Prime ∧ ¬ R p) (N+1)
    A ≤ B + 1 ∧ B ≤ A + ⌈Real.log N⌉₊ + 1

private theorem flat (P : ℕ → Prop) [DecidablePred P] (m n : ℕ) (le : m ≤ n)
    (none : ∀ i, m ≤ i → i < n → ¬ P i) : Nat.count P n = Nat.count P m := by
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  exact ⟨fun h => ⟨lt_of_not_ge fun l => none i l h.1 h.2,h.2⟩,
    fun h => ⟨h.1.trans_le le,h.2⟩⟩

theorem H3_holds : H3 := by
  intro N ge L R A B
  let F := fun p : ℕ => p.Prime ∧ ¬ L p
  let G := fun p : ℕ => p.Prime ∧ ¬ R p
  let c := fun n : ℕ => ⌈Real.log n⌉₊
  have mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : c x ≤ c y :=
    Nat.ceil_mono (Real.log_le_log (by positivity) (by exact_mod_cast h))
  have aux (q : ℕ) (pq : q.Prime) :
      Nat.count F (q+1) ≤ Nat.count G q + 1 ∧
      Nat.count G q ≤ Nat.count F (q+1) + c q := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases eq : q = 2
      · subst q
        have z : Nat.count G 2 = 0 :=
          (flat G 0 2 (by decide) (fun i _ l g => (not_lt_of_ge g.1.two_le) l)).trans (by simp)
        have w : Nat.count F 2 = 0 :=
          (flat F 0 2 (by decide) (fun i _ l g => (not_lt_of_ge g.1.two_le) l)).trans (by simp)
        rw [Nat.count_succ F,w,z]
        split <;> omega
      have l := pq.two_le
      obtain ⟨p,hp,mx⟩ := exists_max_image ((range q).filter Nat.Prime) id
        ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
      obtain ⟨lt,pp⟩ := mem_filter.mp hp
      have less := mem_range.mp lt
      have gap (i : ℕ) (pr : i.Prime) (hi : i < q) : i ≤ p :=
        mx i (mem_filter.mpr ⟨mem_range.mpr hi,pr⟩)
      have prev := ih p less pp
      have f0 := flat F (p+1) q less (fun i a b g => (not_lt_of_ge (gap i g.1 b)) a)
      have g0 := flat G (p+1) q less (fun i a b g => (not_lt_of_ge (gap i g.1 b)) a)
      have inc := mono pp.pos less.le
      have cr : R p → L q := by
        rintro ⟨r,pr,hr,short⟩
        have qr : q ≤ r := le_of_not_gt fun h => (not_lt_of_ge (gap r pr h)) hr
        exact ⟨p,pp,less,lt_of_le_of_lt (sub_le_sub (by exact_mod_cast qr) le_rfl) (short.trans_le
          (Real.log_le_log (by exact_mod_cast pp.pos) (by exact_mod_cast less.le)))⟩
      have jump (hl : L q) (hr : ¬ R p) : c p < c q := by
        obtain ⟨r,pr,lt,short⟩ := hl
        have rp := gap r pr lt
        have no : Real.log p ≤ (q:ℝ)-p := le_of_not_gt fun w => hr ⟨q,pq,less,w⟩
        have cast : ((q-p : ℕ) : ℝ) = (q:ℝ)-p := Nat.cast_sub less.le
        have a : c p ≤ q-p := Nat.ceil_le.mpr (cast.symm ▸ no)
        have b : q-p < c q := Nat.lt_ceil.mpr (by rw [cast]; exact lt_of_le_of_lt (sub_le_sub le_rfl (by exact_mod_cast rp)) short)
        omega
      rw [Nat.count_succ F,f0,g0,Nat.count_succ G]
      have bad : L q → ¬ R p → c p < c q := jump
      have e : ¬ L q → R p → False := fun h g => h (cr g)
      by_cases hl : L q <;> by_cases hr : R p <;>
        simp only [F,G,pq,pp,hl,hr,not_true_eq_false,not_false_eq_true,true_and,
          if_true,if_false] <;> unfold F G at prev <;> first | omega | exact (e hl hr).elim | have := bad hl hr; omega
  obtain ⟨q,hq,mx⟩ := exists_max_image ((range (N+1)).filter Nat.Prime) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  obtain ⟨l,pq⟩ := mem_filter.mp hq
  have le := Nat.le_of_lt_succ (mem_range.mp l)
  have gap (i : ℕ) (pr : i.Prime) (hi : i < N+1) : i ≤ q :=
    mx i (mem_filter.mpr ⟨mem_range.mpr hi,pr⟩)
  change Nat.count F (N+1) ≤ Nat.count G (N+1) + 1 ∧
    Nat.count G (N+1) ≤ Nat.count F (N+1) + c N + 1
  rw [flat F (q+1) (N+1) (by omega) (fun i a b g => (not_lt_of_ge (gap i g.1 b)) a),
    flat G (q+1) (N+1) (by omega) (fun i a b g => (not_lt_of_ge (gap i g.1 b)) a),
    Nat.count_succ G]
  have := aux q pq
  have := mono pq.pos le
  split <;> omega

private theorem negligible : Tendsto (fun n : ℕ => (Real.log n + 2) /
    (Nat.primeCounting n : ℝ)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => Real.log n ^ 2 / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have b : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lim := (a.add (b.const_mul 2)).div_const (Real.log 2 / 2)
  simp only [mul_zero,add_zero,zero_div] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
    positivity
  filter_upwards [eventually_ge_atTop 2,b.eventually (gt_mem_nhds (show 0 < Real.log 2 / 4 by positivity))] with n hn small
  have hn' : 0 < (n:ℝ) := by positivity
  have lg := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)
  have sub := (div_lt_iff₀ hn').mp small
  have h := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have u := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith [show (2:ℝ) ≤ n by exact_mod_cast hn])
  rw [Real.log_pow] at u
  norm_num at u
  have key : (n:ℝ) * (Real.log 2 / 2) ≤ (Nat.primeCounting n : ℝ) * Real.log n := by linarith
  have πpos : 0 < (Nat.primeCounting n : ℝ) := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) key) lg.le
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right key (show 0 ≤ Real.log n + 2 by positivity)]

theorem inclusion (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] (m : ℕ) :
    Nat.count (fun p : ℕ => p.Prime ∧ A p ∧ B p) m +
    Nat.count (fun p : ℕ => p.Prime ∧ ¬ A p) m +
    Nat.count (fun p : ℕ => p.Prime ∧ ¬ B p) m =
    Nat.count Nat.Prime m + Nat.count (fun p : ℕ => p.Prime ∧ ¬ A p ∧ ¬ B p) m := by
  induction m with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    by_cases h : n.Prime <;> by_cases a' : A n <;> by_cases b' : B n <;>
      simp only [h,a',b',not_true_eq_false,not_false_eq_true,and_false,false_and,true_and,
        if_true,if_false] <;> omega

theorem transfer (Q : ℕ → Prop) [DecidablePred Q] {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (Nat.count Q (n+1) : ℝ) / (Nat.primeCounting n : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (Nat.nth Q (n-1)) : ℝ))
      atTop (𝓝 c) := by
  have inf : (Set.ofPred Q).Infinite := by
    intro fin
    have g : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
    have t := g.eventually (eventually_gt_atTop ((fin.toFinset.card : ℝ) / (c/2)))
    obtain ⟨n,hn,hg⟩ := (t.and (h.eventually (lt_mem_nhds (by linarith : c/2 < c)))).exists
    have w := (div_lt_iff₀ (by linarith : 0 < c/2)).mp hn
    have pos : 0 < (Nat.primeCounting n : ℝ) :=
      lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (fin.toFinset.card : ℝ) / (c/2)) hn
    have d := (lt_div_iff₀ pos).mp hg
    have ub : (Nat.count Q (n+1) : ℝ) ≤ fin.toFinset.card := by exact_mod_cast Nat.count_le_card fin (n+1)
    linarith
  have g : Tendsto (fun n : ℕ => Nat.nth Q (n-1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    exact le_trans (by omega : b ≤ n-1) ((Nat.nth_strictMono inf).id_le _)
  refine (h.comp g).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,Nat.count_nth_succ (p:=Q) (fun hf => (inf hf).elim),
    Nat.sub_add_cancel hn]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a288907.main := by
  intro h2 h3 bound
  have pos : 0 < (1 - Real.exp (-1))^2 := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)
    exact pow_pos (by linarith) _
  let L := fun p : ℕ => (∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℝ) - q) < Real.log p)
  let R := fun p : ℕ => (∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p)
  have h1 : Tendsto (fun N : ℕ =>
      (Nat.count (fun p : ℕ => p.Prime ∧ ¬ L p) (N+1) : ℝ) / (Nat.primeCounting N : ℝ))
      atTop (𝓝 (Real.exp (-1))) := by
    let A := fun N => (Nat.count (fun p : ℕ => p.Prime ∧ ¬ L p) (N+1) : ℝ)
    let B := fun N => (Nat.count (fun p : ℕ => p.Prime ∧ ¬ R p) (N+1) : ℝ)
    let D := fun N => (Nat.primeCounting N : ℝ)
    have van : Tendsto (fun n => (A n - B n) / D n) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ negligible
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Function.comp_apply,abs_div,abs_of_nonneg (by unfold D; positivity : 0 ≤ D n)]
      apply div_le_div_of_nonneg_right _ (by unfold D; positivity)
      have ab : A n ≤ B n + 1 ∧ B n ≤ A n + (⌈Real.log n⌉₊ : ℝ) + 1 := by
        unfold A B L R
        exact_mod_cast bound n hn
      have cl := Nat.ceil_lt_add_one (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ)))
      have nn : 0 ≤ (⌈Real.log n⌉₊ : ℝ) := by positivity
      rw [abs_le]
      constructor <;> linarith
    have right : Tendsto (fun n => B n / D n) atTop (𝓝 (Real.exp (-1))) := h2
    simpa only [sub_div, sub_add_cancel, zero_add] using van.add right
  unfold H1 at h2
  unfold H2 at h3
  apply transfer (fun p : ℕ => p.Prime ∧ L p ∧ R p) pos
  have base : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have t := ((base.sub h1).sub h2).add h3
  rw [show (1 - Real.exp (-1))^2 = 1 - Real.exp (-1) - Real.exp (-1) + Real.exp (-1)^2 by ring]
  refine t.congr' ?_
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with N hN
  have nz : (Nat.primeCounting N : ℝ) ≠ 0 := by positivity
  have e := congrArg (fun t : ℕ => (t : ℝ)) (inclusion L R (N+1))
  push_cast at e
  change (Nat.count (fun p : ℕ => p.Prime ∧ L p ∧ R p) (N+1) : ℝ) + _ + _ = (Nat.primeCounting N : ℝ) + _ at e
  field_simp
  linarith!

end
end OMA.R_oeis_a288907_R2
