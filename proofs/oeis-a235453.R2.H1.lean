import OMAReductions.R_oeis_a235453_R2

-- Step oeis-a235453.R2.H1
-- Credit: @charlesbreeze
-- Credit: @Jakeybakeypants for the OEIS statement.
-- Source: https://oeis.org/A235453
-- Credit: @thatoneguy006 for the first-moment reduction and its references.
-- Source: https://lefttosolve.com/r/188413
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5d2d11f96c7128a35c8e48fd07f3383e5e96afab/reductions/oeis-a235453.R2.lean
-- Source: https://arxiv.org/abs/2609.25133
-- Credit: Guy and Kelly, The no-three-in-line problem, cited in the reduction.
-- The counting argument and Lean proof here were developed by GPT-6.

open Finset Real OMA.S_oeis_a235453
open scoped Classical
noncomputable section
namespace GridTriples

abbrev Pt := ℤ × ℤ
def grid (n : ℕ) : Finset Pt := Ico 0 (n : ℤ) ×ˢ Ico 0 (n : ℤ)
def bad (s : Finset Pt) := (s.powersetCard 3).filter fun r => ¬ NoThreeInLine r

def remPt (d : ℕ) (p : Pt) : Pt := (p.1 % d, p.2 % d)
def pairs (n d : ℕ) :=
  (grid n ×ˢ grid n).filter fun z =>
    remPt d z.1 = remPt d z.2 ∧ toLex z.1 < toLex z.2
def nums (d : ℕ) := (range d).filter fun a => d.Coprime a

def mix (d a : ℕ) (x y : ℤ) := x + a * ((y-x)/d)
def mid (d a : ℕ) (p q : Pt) : Pt := (mix d a p.1 q.1, mix d a p.2 q.2)

lemma segment {x y : ℤ} {d a : ℕ} (ha : 0 < a) (had : a < d)
    (h : x % d = y % d) :
    (d : ℤ) * (mix d a x y - x) = a * (y - x) ∧
    min x y ≤ mix d a x y ∧ mix d a x y ≤ max x y ∧
    (x < y → x < mix d a x y ∧ mix d a x y < y) := by
  have hd : (0 : ℤ) < d := by omega
  have ha' : (0 : ℤ) < a := by omega
  have had' : (a : ℤ) < d := by omega
  have dv : (d : ℤ) ∣ y - x := Int.modEq_iff_dvd.mp h
  have e : (d : ℤ) * (mix d a x y - x) = a * (y - x) := by
    unfold mix
    rw [add_sub_cancel_left, mul_left_comm, Int.mul_ediv_cancel' dv]
  refine ⟨e, ?_⟩
  rcases lt_trichotomy x y with lt|eq|gt
  · rw [min_eq_left lt.le, max_eq_right lt.le]
    have u : x < mix d a x y := by nlinarith
    have v : mix d a x y < y := by nlinarith [mul_pos (sub_pos.mpr had') (sub_pos.mpr lt)]
    exact ⟨u.le, v.le, fun _ => ⟨u, v⟩⟩
  · subst y
    simp [mix]
  · rw [min_eq_right gt.le, max_eq_left gt.le]
    exact ⟨by nlinarith [mul_pos (sub_pos.mpr had') (sub_pos.mpr gt)],
      by nlinarith, fun hlt => False.elim (lt_asymm gt hlt)⟩

lemma tri_eq {α : Type} [LinearOrder α] {x y z u v w : α}
    (xy : x < y) (yz : y < z) (uv : u < v) (vw : v < w)
    (eq : ({x, y, z} : Finset α) = {u, v, w}) :
    x = u ∧ y = v ∧ z = w := by
  have hx : x ∈ ({u,v,w} : Finset α) := by rw [← eq]; simp
  have hu : u ∈ ({x,y,z} : Finset α) := by rw [eq]; simp
  have hz : z ∈ ({u,v,w} : Finset α) := by rw [← eq]; simp
  have hw : w ∈ ({x,y,z} : Finset α) := by rw [eq]; simp
  have hy : y ∈ ({u,v,w} : Finset α) := by rw [← eq]; simp
  simp only [mem_insert, mem_singleton] at hx hu hz hw hy
  grind

lemma fraction_unique {d a e b : ℕ} (ca : d.Coprime a) (cb : e.Coprime b)
    (hd : 0 < d) {x y z : ℤ} (ne : x ≠ y)
    (f : (d : ℤ) * (z - x) = a * (y - x))
    (g : (e : ℤ) * (z - x) = b * (y - x)) : d = e ∧ a = b := by
  have cross : (a : ℤ) * e = b * d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne.symm)
    linear_combination (d : ℤ) * g - (e : ℤ) * f
  have h : a * e = b * d := by exact_mod_cast cross
  have eq := Nat.dvd_antisymm
    (ca.dvd_of_dvd_mul_left (show d ∣ a * e from h.symm ▸ dvd_mul_left d b))
    (cb.dvd_of_dvd_mul_left (show e ∣ b * d from h ▸ dvd_mul_left e a))
  subst e
  exact ⟨rfl, mul_right_cancel₀ hd.ne' h⟩

abbrev Code := (_d : ℕ) × ℕ × Pt × Pt
def codes (n : ℕ) : Finset Code :=
  (Icc 2 n).sigma fun d => nums d ×ˢ pairs n d

def tri (c : Code) : Finset Pt :=
  {c.2.2.1, mid c.1 c.2.1 c.2.2.1 c.2.2.2, c.2.2.2}

structure Valid (n d a : ℕ) (p q : Pt) : Prop where
  pos : 0 < d
  cop : d.Coprime a
  hp : p ∈ grid n
  hq : q ∈ grid n
  hm : mid d a p q ∈ grid n
  lt : toLex p < toLex (mid d a p q)
  gt : toLex (mid d a p q) < toLex q
  ex : (d : ℤ) * ((mid d a p q).1 - p.1) = a * (q.1 - p.1)
  ey : (d : ℤ) * ((mid d a p q).2 - p.2) = a * (q.2 - p.2)

lemma valid {n d a : ℕ} {p q : Pt} (h : (⟨d,a,p,q⟩ : Code) ∈ codes n) :
    Valid n d a p q := by
  simp only [codes, mem_sigma, mem_Icc, mem_product, nums, mem_filter,
    mem_range, pairs, remPt, Prod.mk.injEq, Prod.Lex.toLex_lt_toLex] at h
  obtain ⟨⟨hd,_⟩, ⟨had,ca⟩, ⟨hp,hq⟩, ⟨hx,hy⟩, hlt⟩ := h
  have ha : 0 < a := by
    by_contra! he
    have := Nat.eq_zero_of_le_zero he
    subst a
    simp at ca
    omega
  obtain ⟨ex,lx,ux,sx⟩ := segment ha had hx
  obtain ⟨ey,ly,uy,sy⟩ := segment ha had hy
  refine ⟨by omega, ca, hp, hq, ?_, ?_, ?_, ex, ey⟩
  · simp only [grid, mid, mem_product, mem_Ico] at hp hq ⊢
    omega
  · rw [Prod.Lex.toLex_lt_toLex]
    exact hlt.elim (fun h => .inl (sx h).1) (fun h => .inr ⟨by change p.1 = mix d a p.1 q.1; omega, (sy h.2).1⟩)
  · rw [Prod.Lex.toLex_lt_toLex]
    exact hlt.elim (fun h => .inl (sx h).2) (fun h => .inr ⟨by change mix d a p.1 q.1 = q.1; omega, (sy h.2).2⟩)

set_option maxHeartbeats 600000 in
lemma count_codes (n : ℕ) : (codes n).card ≤ (bad (grid n)).card := by
  apply card_le_card_of_injOn tri
  · rintro ⟨d,a,p,q⟩ h
    have v := valid (n := n) (d := d) (a := a) (p := p) (q := q) h
    let z := mid d a p q
    have pm : p ≠ z := fun e => v.lt.ne (congrArg toLex e)
    have mq : z ≠ q := fun e => v.gt.ne (congrArg toLex e)
    have pq : p ≠ q := fun e => (v.lt.trans v.gt).ne (congrArg toLex e)
    change ({p,z,q} : Finset Pt) ∈ bad (grid n)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by simp [pm,pq,mq]⟩, ?_⟩
    · simp [insert_subset_iff, v.hp, v.hq, show z ∈ grid n from v.hm]
    · intro good
      apply good p (by simp) z (by simp) q (by simp) pm pq mq
      apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 from by exact_mod_cast v.pos.ne')
      have ex : (d : ℤ) * (z.1 - p.1) = a * (q.1 - p.1) := v.ex
      have ey : (d : ℤ) * (z.2 - p.2) = a * (q.2 - p.2) := v.ey
      linear_combination (q.2 - p.2) * ex - (q.1 - p.1) * ey
  · rintro ⟨d,a,p,q⟩ h ⟨e,b,u,w⟩ g eq
    have v := valid (n := n) (d := d) (a := a) (p := p) (q := q) h
    have t := valid (n := n) (d := e) (a := b) (p := u) (q := w) g
    have te := congrArg (Finset.image (@toLex Pt)) eq
    simp only [tri, image_insert, image_singleton] at te
    obtain ⟨rfl₁,rfl₂,rfl₃⟩ := tri_eq v.lt v.gt t.lt t.gt te
    have ep : p = u := congrArg ofLex rfl₁
    have eq' : q = w := congrArg ofLex rfl₃
    subst u w
    have em : mid d a p q = mid e b p q := congrArg ofLex rfl₂
    have tx := t.ex
    have ty := t.ey
    rw [← em] at tx ty
    have both : d = e ∧ a = b := by
      by_cases dx : p.1 = q.1
      · have dy : p.2 ≠ q.2 := fun h => (v.lt.trans v.gt).ne (congrArg toLex (Prod.ext dx h))
        exact fraction_unique v.cop t.cop v.pos dy v.ey ty
      · exact fraction_unique v.cop t.cop v.pos dx v.ex tx
    obtain ⟨rfl,rfl⟩ := both
    rfl

@[simp] lemma card_grid (n : ℕ) : (grid n).card = n^2 := by
  simp [grid, Int.card_Ico, pow_two]

lemma rem_in {d : ℕ} (hd : 0 < d) (p : Pt) : remPt d p ∈ grid d := by
  have h : (0 : ℤ) < d := by exact_mod_cast hd
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩,
    mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩⟩

lemma pairs_bound (n d : ℕ) (hd : 0 < d) :
    (n : ℝ)^4 / d^2 ≤ 2 * (pairs n d).card + (n : ℝ)^2 := by
  let A := grid n
  let B := grid d
  let r := remPt d
  let m := fun x => (A.filter fun p => r p = x).card
  let U := (A ×ˢ A).filter fun z => r z.1 = r z.2
  have hm : ∑ x ∈ B, m x = n^2 := by
    have h : ∀ p ∈ A, r p ∈ B := fun p _ => rem_in hd p
    exact (card_eq_sum_card_fiberwise h).symm.trans (card_grid n)
  have hU : ∑ x ∈ B, (m x)^2 = U.card := by
    have h : ∀ z ∈ U, r z.1 ∈ B := fun z _ => rem_in hd _
    rw [card_eq_sum_card_fiberwise h]
    refine sum_congr rfl fun x _ => ?_
    let C := A.filter fun p => r p = x
    have eq : U.filter (fun z => r z.1 = x) = C ×ˢ C := by
      ext z
      simp only [U,C,mem_filter,mem_product]
      grind
    rw [eq, card_product, sq]
  have count : n^4 ≤ d^2 * U.card := by
    have h := sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) m
    simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hm, hU,
      B, card_grid, ← pow_mul] using h
  have splitU : U.card ≤ 2 * (pairs n d).card + n^2 := by
    let f := fun z : Pt × Pt => toLex z.1 < toLex z.2
    let g := fun z : Pt × Pt => toLex z.2 < toLex z.1
    have a : (U.filter f).card ≤ (pairs n d).card := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,
        (mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
    let V := U.filter fun z => ¬ f z
    have b : (V.filter g).card ≤ (pairs n d).card := by
      apply card_le_card_of_injOn Prod.swap _ (Prod.swap_injective.injOn)
      rintro ⟨p,q⟩ h
      change (p,q) ∈ V.filter g at h
      simp only [V,U,g,mem_filter,mem_product] at h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1.1.2,h.1.1.1.1⟩,h.1.1.2.symm,h.2⟩
    have c : (V.filter fun z => ¬g z).card ≤ n^2 := by
      rw [← card_grid n]
      have dia : ∀ z ∈ V.filter (fun z => ¬g z), z.1 = z.2 := by
        intro z hz
        exact congrArg ofLex (le_antisymm (le_of_not_gt (mem_filter.mp hz).2)
          (le_of_not_gt (mem_filter.mp (mem_filter.mp hz).1).2))
      apply card_le_card_of_injOn Prod.fst
      · intro z hz
        exact (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1).1
      · intro u hu v hv eq
        exact Prod.ext eq ((dia u hu).symm.trans (eq.trans (dia v hv)))
    have one : (U.filter f).card + V.card = U.card := card_filter_add_card_filter_not f
    have two := card_filter_add_card_filter_not (s := V) g
    omega
  have z := count.trans (Nat.mul_le_mul_left _ splitU)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < d^2), mul_comm]
  exact_mod_cast z

def weight (d : ℕ) : ℝ := d.totient / (d : ℝ)^2

lemma weight_nn (d : ℕ) : 0 ≤ weight d := by unfold weight; positivity

-- The divisor sum of the totient converts the harmonic series to a
-- lower bound on the contribution from reduced fractions.
lemma sum_weights (n : ℕ) (hn : 1 ≤ n) :
    3/5 * log n - 1 ≤ ∑ d ∈ Icc 2 n, weight d := by
  let J := Icc 1 n
  let P := J ×ˢ J
  let F := fun z : ℕ × ℕ => z.1 * z.2
  let h := fun z : ℕ × ℕ => weight z.1 * (1 / (z.2 : ℝ)^2)
  have fibre (k : ℕ) (hk : k ∈ J) :
      ∑ z ∈ P with F z = k, h z = (k : ℝ)⁻¹ := by
    obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
    have seteq : P.filter (fun z => F z = k) = k.divisorsAntidiagonal := by
      ext ⟨i,j⟩
      simp only [P,J,F,mem_filter,mem_product,mem_Icc,Nat.mem_divisorsAntidiagonal]
      constructor
      · exact fun a => ⟨a.2,by omega⟩
      rintro ⟨e,_⟩
      have hi : 0 < i := by by_contra! a; simp [show i = 0 by omega] at e; omega
      have hj : 0 < j := by by_contra! a; simp [show j = 0 by omega] at e; omega
      have ui := Nat.le_mul_of_pos_right i hj
      have uj := Nat.le_mul_of_pos_left j hi
      omega
    rw [seteq]
    calc
      _ = ∑ z ∈ k.divisorsAntidiagonal, (z.1.totient : ℝ) / (k : ℝ)^2 := by
        apply sum_congr rfl
        intro z hz
        unfold h weight
        rw [div_mul_div_comm, mul_one, ← mul_pow, ← Nat.cast_mul,
          (Nat.mem_divisorsAntidiagonal.mp hz).1]
      _ = (k : ℝ)⁻¹ := by
        rw [Nat.sum_divisorsAntidiagonal (fun i _ => (i.totient : ℝ) / (k : ℝ)^2),
          ← sum_div, ← Nat.cast_sum, Nat.sum_totient]
        have : (k : ℝ) ≠ 0 := by positivity
        field_simp
  have hlog : log n ≤ ∑ z ∈ P, h z := calc
    _ ≤ log ↑(n+1) := log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    _ ≤ (harmonic n : ℝ) := log_add_one_le_harmonic _
    _ = ∑ k ∈ J, (k : ℝ)⁻¹ := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ = ∑ k ∈ J, ∑ z ∈ P with F z = k, h z := sum_congr rfl fun k hk => (fibre k hk).symm
    _ ≤ ∑ z ∈ P, h z := by
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
        mul_nonneg (weight_nn _) (by positivity)
  have up : ∑ j ∈ J, 1 / (j : ℝ)^2 ≤ 5/3 := calc
    _ ≤ ∑' j : ℕ, 1 / (j : ℝ)^2 := hasSum_zeta_two.summable.sum_le_tsum J (fun _ _ => by positivity)
    _ = π^2/6 := hasSum_zeta_two.tsum_eq
    _ ≤ _ := by nlinarith [pi_lt_d2,pi_pos]
  have split : (∑ i ∈ J, weight i) = 1 + ∑ i ∈ Icc 2 n, weight i := by
    have he : J = insert 1 (Icc 2 n) := by ext i; simp [J]; omega
    rw [he, sum_insert (by simp)]
    simp [weight]
  have fact : ∑ z ∈ P, h z = (∑ i ∈ J, weight i) * ∑ j ∈ J, 1 / (j : ℝ)^2 := by
    rw [sum_product, sum_mul_sum]
  rw [fact] at hlog
  have z := hlog.trans (mul_le_mul_of_nonneg_left up (sum_nonneg fun _ _ => weight_nn _))
  rw [split] at z
  linarith

lemma triple_bound (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ)^4 * (3/5 * log n - 2) ≤ 2 * (bad (grid n)).card := by
  let J := Icc 2 n
  have cnt : ((codes n).card : ℝ) = ∑ d ∈ J, (d.totient : ℝ) * (pairs n d).card := by
    unfold codes
    rw [card_sigma,Nat.cast_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [card_product,Nat.cast_mul]
    rfl
  have tot : ∑ d ∈ J, (d.totient : ℝ) ≤ (n : ℝ)^2 := calc
    _ ≤ ∑ _ ∈ J, (n : ℝ) := sum_le_sum fun d hd => by
      exact_mod_cast (Nat.totient_le d).trans (mem_Icc.mp hd).2
    _ = (J.card : ℝ) * n := by simp
    _ ≤ _ := by
      have h : J.card ≤ n := by simp [J]
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have localCount (d : ℕ) (hd : d ∈ J) :
      (n : ℝ)^4 * weight d ≤ 2 * ((d.totient : ℝ) * (pairs n d).card) +
        (d.totient : ℝ) * (n : ℝ)^2 := by
    have b := pairs_bound n d (by have := (mem_Icc.mp hd).1; omega)
    unfold weight
    calc
      _ = (d.totient : ℝ) * ((n : ℝ)^4 / (d : ℝ)^2) := by ring
      _ ≤ _ := by
        convert! mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) d.totient) using 1
        ring
  have h := sum_le_sum localCount
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← cnt, ← sum_mul] at h
  have lo := mul_le_mul_of_nonneg_left (sum_weights n hn) (show (0 : ℝ) ≤ n^4 by positivity)
  have high := mul_le_mul_of_nonneg_right tot (show (0 : ℝ) ≤ n^2 by positivity)
  have c : ((codes n).card : ℝ) ≤ (bad (grid n)).card := by exact_mod_cast count_codes n
  change (n : ℝ)^4 * (3/5 * log n - 1) ≤ (n : ℝ)^4 * ∑ d ∈ J, weight d at lo
  linarith only [lo, high, h, c]

-- Interchange the board and triple sums. Each collinear triple is
-- contained in exactly the same number of boards.
def boards (n : ℕ) := (grid n).powersetCard (2*n)
def mean (n : ℕ) := (∑ s ∈ boards n, ((bad s).card : ℝ)) / (boards n).card

lemma moments (n : ℕ) (hn : 2 ≤ n) :
    mean n * ((n^2).choose 3 : ℝ) = ((bad (grid n)).card : ℝ) * (2*n).choose 3 := by
  have k : 3 ≤ 2*n := by omega
  have small : 2*n ≤ n^2 := by nlinarith
  let A := bad (grid n)
  have eq (s : Finset Pt) (hs : s ∈ boards n) :
      bad s = A.filter (· ⊆ s) := by
    have sub := (mem_powersetCard.mp hs).1
    ext r
    simp only [A,bad,mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans sub,h.1.2⟩,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
  have completions : ∑ s ∈ boards n, (bad s).card =
      (bad (grid n)).card * (n^2-3).choose (2*n-3) := calc
    _ = ∑ s ∈ boards n, ∑ r ∈ A, if r ⊆ s then 1 else 0 :=
      sum_congr rfl fun s hs => by rw [eq s hs, card_filter]
    _ = ∑ _ ∈ A, (n^2-3).choose (2*n-3) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      obtain ⟨sub,three⟩ := mem_powersetCard.mp (mem_filter.mp hr).1
      rw [← card_filter, boards, card_filter_powersetCard_subset _ _ _ sub (by omega),
        three, card_grid]
    _ = _ := by simp [A]
  have bn : (boards n).card = (n^2).choose (2*n) := by simp [boards]
  have pos : (0 : ℝ) < ((n^2).choose (2*n) : ℝ) := by exact_mod_cast Nat.choose_pos small
  unfold mean
  rw [← Nat.cast_sum, completions, bn, div_mul_eq_mul_div, div_eq_iff pos.ne']
  have count : (bad (grid n)).card * (n^2-3).choose (2*n-3) * (n^2).choose 3 =
      (bad (grid n)).card * (2*n).choose 3 * (n^2).choose (2*n) := by
    calc
      _ = (bad (grid n)).card * ((n^2).choose 3 * (n^2-3).choose (2*n-3)) := by ac_rfl
      _ = (bad (grid n)).card * ((n^2).choose (2*n) * (2*n).choose 3) :=
        congrArg ((bad (grid n)).card * ·) (Nat.choose_mul k).symm
      _ = _ := by ac_rfl
  exact_mod_cast count

lemma probability (n : ℕ) (hn : 200 ≤ n) :
    79 * ((bad (grid n)).card : ℝ) ≤ 10 * (n : ℝ)^3 * mean n := by
  have lo : 79 * n^3 ≤ 60 * (2*n).choose 3 := by
    have e := Nat.descFactorial_eq_factorial_mul_choose (2*n) 3
    norm_num [Nat.descFactorial, Nat.factorial] at e
    have t : (2*n-2) * ((2*n-1) * (2*n)) + 12*n^2 = 8*n^3 + 4*n := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
      simp only [mul_add, mul_one, Nat.add_sub_cancel_left, show 2 + 2*u - 1 = 1 + 2*u by omega]
      ring
    have bound : 12*n^2*10 ≤ n^3 := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (n^2) hn]
    nlinarith
  have hi : 6 * (n^2).choose 3 ≤ (n^2)^3 := by
    have e := Nat.descFactorial_le_pow (n^2) 3
    rw [Nat.descFactorial_eq_factorial_mul_choose] at e
    exact e
  have a : 79 * (n : ℝ)^3 ≤ 60 * ((2*n).choose 3 : ℝ) := by exact_mod_cast lo
  have b : 6 * ((n^2).choose 3 : ℝ) ≤ ((n : ℝ)^2)^3 := by exact_mod_cast hi
  have m : 0 ≤ mean n := by unfold mean; positivity
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n^3 by positivity)
  calc
    _ = (bad (grid n)).card * (79 * (n : ℝ)^3) := by ring
    _ ≤ (bad (grid n)).card * (60 * ((2*n).choose 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    _ = 10 * mean n * (6 * ((n^2).choose 3 : ℝ)) := by
      rw [show 10 * mean n * (6 * ((n^2).choose 3 : ℝ)) =
        60 * (mean n * ((n^2).choose 3 : ℝ)) by ring, moments n (by omega)]
      ring
    _ ≤ 10 * mean n * ((n : ℝ)^2)^3 := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

-- Keep just the term of degree 2n in (1+1/n)^(n^2).
lemma log_bound (n : ℕ) (hn : 2 ≤ n) :
    log (boards n).card ≤ 2 * n * log n + n := by
  have np : (0 : ℝ) < n := by positivity
  have m : 2*n ≤ n^2 := by nlinarith
  have h : (boards n).card = (n^2).choose (2*n) := by simp [boards]
  have pos : (0 : ℝ) < ((n^2).choose (2*n) : ℝ) := by exact_mod_cast Nat.choose_pos m
  rw [h]
  let t := (n : ℝ)⁻¹
  have tp : 0 < t := inv_pos.mpr np
  have b : t^(2*n) * ((n^2).choose (2*n) : ℝ) ≤ (t+1)^(n^2) := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact single_le_sum
      (f := fun i : ℕ => t^i * (↑((n^2).choose i) : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le m))
  have w := log_le_log (by positivity) b
  rw [log_mul (by positivity) pos.ne', log_pow, log_pow, show log t = -log n from log_inv _] at w
  push_cast at w
  have l : log (t+1) ≤ t := by linarith [log_le_sub_one_of_pos (show 0 < t+1 by positivity)]
  have hlt := mul_le_mul_of_nonneg_left l (sq_nonneg (n : ℝ))
  rw [show (n : ℝ)^2 * t = n by unfold t; field_simp] at hlt
  linarith

lemma compare (n : ℕ) (hn : 200 ≤ n) (hl : 200 ≤ log n) :
    100 * log (boards n).card < 87 * mean n := by
  have h := triple_bound n (by omega)
  have p := probability n hn
  have t := log_bound n (by omega)
  have np : (0 : ℝ) < n := by positivity
  have q : (n : ℝ) * (3/5 * log n - 2) * 79 ≤ 20 * mean n := by
    apply le_of_mul_le_mul_left _ (pow_pos np 3)
    linarith only [h,p]
  have r := mul_le_mul_of_nonneg_left hl np.le
  linarith only [q,r,np,t]

end GridTriples
end

theorem OMA.solution : OMA.R_oeis_a235453_R2.H1 := by
  unfold OMA.R_oeis_a235453_R2.H1
  rw [← Filter.eventually_atTop]
  have large : Filter.Tendsto (fun n : ℕ => log (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (200 : ℕ), large.eventually (Filter.eventually_ge_atTop 200)]
    with n hn hl
  exact GridTriples.compare n hn hl
