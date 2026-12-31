import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
# Erdős 470, odd weird numbers with initial prime powers 3, 5, 7, 11 and 1451^i

Write q for the next prime, at least 1453 and bounded above by 1800 using the divisor sum. The product limit
gives i + j ≤ 3 for its exponent j. The proper divisors of 1155 give
all sums from 3 to 1146. Combine three copies at scales 1, 1451, q
and add the other layers to cover a central interval. The ratio bound
keeps the next prime below 10000. The full product bound controls the
final prime. This lets us grow the interval twice more.
A separate search certifies that the divisor sum exceeds twice the
number by at least 245000. Represent that excess and take the complement.

-- Credit: @seionwon
-/

namespace OddWeirdNv1617

/- Two adjacent intervals with integral endpoints leave no gap if
the left endpoint advances by at most one past the upper endpoint. -/
private lemma sweep {a p q h x m n : ℕ} (hpq : p ≤ q)
    (hstep : (m + 1) * p ≤ m * q + h + 1)
    (hm : m ≤ n) (hl : a + m * p ≤ x) (hu : x ≤ a + n * q + h) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ a + i * p ≤ x ∧ x ≤ a + i * q + h := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨m, le_rfl, le_rfl, hl, hu⟩
  | succ n hn ih =>
    by_cases hlast : a + (n + 1) * p ≤ x
    · exact ⟨n + 1, by omega, le_rfl, hlast, hu⟩
    · have hmore := Nat.mul_le_mul_left (n - m) hpq
      rw [Nat.sub_mul, Nat.sub_mul] at hmore
      rw [Nat.add_mul,one_mul] at hlast hstep
      have hp := Nat.mul_le_mul_right p hn
      have hq := Nat.mul_le_mul_right q hn
      obtain ⟨j, hj, hjn, ht⟩ := ih (by omega)
      exact ⟨j, hj, by omega, ht⟩

private lemma mix_low {p q x : ℕ} (hp : p ≤ 1459) (hpq : p + 2 ≤ q)
    (hg : q ≤ p + 1144) (hl : 3 + 3 * p + 3 * q + 158 * p ≤ x)
    (hu : 2 * x ≤ 1149 * (1 + p + q)) :
    ∃ a b c : ℕ, 3 ≤ a ∧ a ≤ 1146 ∧ 3 ≤ b ∧ b ≤ 1146 ∧
      3 ≤ c ∧ c ≤ 1146 ∧ x = a + b * p + c * q := by
  let A := 3 + 3 * p + 3 * q
  obtain ⟨i, _, hi, hli, hui⟩ := sweep (a := A) (p := p) (q := q) (h := 1143)
    (m := 158) (n := 1143) (x := x) (by omega) (by omega) (by decide) hl
    (by unfold A; omega)
  have hd : i * (q - p) + i * p = i * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (show p ≤ q by omega)]
  obtain ⟨j, _, hj, hv, hw⟩ := sweep (a := A + i * p) (p := q - p) (q := q - p)
    (h := 1143) (m := 0) (n := i) (x := x) le_rfl (by simp; omega) (by omega)
    (by simpa using hli) (by omega)
  have hy : j * (q - p) + j * p = j * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (show p ≤ q by omega)]
  have hz := Nat.mul_le_mul_right p hj
  refine ⟨3 + (x - (A + i * p + j * (q - p))), 3 + (i - j), 3 + j,
    by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.sub_mul]
  unfold A at *
  omega

private lemma fill_digit {a n h x d : ℕ} (hd : d ≤ h + 1)
    (hl : a ≤ x) (hu : x ≤ a + n * d + h) :
    ∃ i y : ℕ, i ≤ n ∧ y ≤ h ∧ x = a + i * d + y := by
  obtain ⟨i, _, hi, hl', hu'⟩ := sweep (a := a) (p := d) (q := d)
    (m := 0) (n := n) (x := x) (h := h) le_rfl (by simpa using hd)
    (Nat.zero_le _) (by simpa using hl) hu
  exact ⟨i, x - (a + i*d), hi, by omega, by omega⟩

private def edge (p : ℕ) := 161 * p + 5403

private lemma mix {p q x : ℕ} (hp : 1151 ≤ p) (hp' : p ≤ 1459)
    (hpq : p + 2 ≤ q) (hq : q ≤ 1800)
    (hl : edge p ≤ x) (hu : x + edge p ≤ 1149 * (1 + p + q)) :
    ∃ a b c : ℕ, 3 ≤ a ∧ a ≤ 1146 ∧ 3 ≤ b ∧ b ≤ 1146 ∧
      3 ≤ c ∧ c ≤ 1146 ∧ x = a + b * p + c * q := by
  unfold edge at *
  have hg : q ≤ p + 1144 := by omega
  by_cases he : 2*x ≤ 1149*(1+p+q)
  · exact mix_low hp' hpq hg (by omega) he
  obtain ⟨a,b,c,ha,ha',hb,hb',hc,hc',h⟩ :=
    mix_low (x := 1149*(1+p+q)-x) hp' hpq hg (by omega) (by omega)
  have hbp := Nat.mul_le_mul_right p hb'
  have hcq := Nat.mul_le_mul_right q hc'
  refine ⟨1149-a, 1149-b, 1149-c, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_⟩
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

private def coeff (top : Bool) (a : ℕ) : Prop :=
  if top then a = 0 ∨ a = 1155 else a ≤ 1149 ∧ a ≠ 2 ∧ a ≠ 1147

private def draws : List (ℕ × Bool) → ℕ → Prop
  | [], t => t = 0
  | (w,b) :: ws, t => ∃ a r, coeff b a ∧ draws ws r ∧ t = a*w+r

private def band (E T : ℕ) (ws : List (ℕ × Bool)) : Prop :=
  ∀ x, E ≤ x → x+E ≤ T → draws ws x

private def start (p q : ℕ) := [(1,false),(p,false),(q,false)]

private lemma band_init {p q : ℕ} (hp : 1151 ≤ p) (hp' : p ≤ 1459)
    (hpq : p + 2 ≤ q) (hq : q ≤ 1800) :
    band (edge p) (1149*(1+p+q)) (start p q) := by
  intro x hx hx'
  obtain ⟨a,b,c,ha,ha',hb,hb',hc,hc',he⟩ := mix hp hp' hpq hq hx hx'
  simp only [start, draws, coeff, Bool.false_eq_true, if_false]
  exact ⟨a, b*p+c*q, by omega, ⟨b, c*q, by omega, ⟨c, 0, by omega, rfl, by omega⟩, rfl⟩,
    by omega⟩

private lemma band_top {E T w : ℕ} {ws : List (ℕ × Bool)}
    (hs : band E T ws) (hg : 2*E+1155*w ≤ T+1) :
    band E (T+1155*w) ((w,true)::ws) := by
  intro x hl hu
  rw [draws]
  by_cases hx : x+E ≤ T
  · exact ⟨0, x, by simp [coeff], hs x hl hx, by omega⟩
  · exact ⟨1155, x-1155*w, by simp [coeff], hs _ (by omega) (by omega), by omega⟩

private lemma band_proper {E T w : ℕ} {ws : List (ℕ × Bool)}
    (hs : band E T ws) (hw : 0 < w) (hg : 2*E+2*w ≤ T+1) :
    band E (T+1149*w) ((w,false)::ws) := by
  intro x hl hu
  rw [draws]
  by_cases ht : E + 1149*w ≤ x
  · exact ⟨1149,x-1149*w,by simp [coeff],hs _ (by omega) (by omega),by omega⟩
  obtain ⟨i,y,hi,hy,he⟩ := fill_digit (a := E) (n := 1149) (x := x)
    (h := w-1) (d := w) (by omega) hl (by omega)
  by_cases h : i = 2 ∨ i = 1147
  · have hi' : i*w = (i-1)*w + w := by
      conv => lhs; rw [show i = (i-1)+1 by omega, Nat.add_mul, one_mul]
    exact ⟨i-1, E+y+w, by simp [coeff]; omega, hs _ (by omega) (by omega), by omega⟩
  · exact ⟨i, E+y, by simp [coeff]; omega, hs _ (by omega) (by omega), by omega⟩

private def pick (S : Finset ℕ) (a : ℕ) := ∃ U ⊆ S, ∑ d ∈ U, d = a

private def covers (S : Finset ℕ) (hi : ℕ) : Prop := ∀ a, 3 ≤ a → a ≤ hi → pick S a

private lemma raise {S : Finset ℕ} {hi w : ℕ} (hs : covers S hi)
    (hw : w ∉ S) (hg : w+2 ≤ hi) : covers (insert w S) (hi+w) := by
  intro a ha hu
  by_cases h : a ≤ hi
  · obtain ⟨U, hU, hx⟩ := hs a ha h
    exact ⟨U, hU.trans (Finset.subset_insert _ _), hx⟩
  · obtain ⟨U, hU, hx⟩ := hs (a-w) (by omega) (by omega)
    have hn : w ∉ U := fun h => hw (hU h)
    exact ⟨insert w U, Finset.insert_subset_insert w hU, by rw [Finset.sum_insert hn, hx]; omega⟩

private def smallSet : Finset ℕ := {385,231,165,105,77,55,35,33,21,15,11,1,3,5,7}

private lemma pick1155 {a : ℕ} (hc : coeff false a) : pick smallSet a := by
  have h0 : covers {1,3,5,7} 13 := by
    intro x hx hx'
    interval_cases x
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1,3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1,5}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{3,5}, by decide, by decide⟩
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{3,7}, by decide, by decide⟩
    · exact ⟨{1,3,7}, by decide, by decide⟩
    · exact ⟨{5,7}, by decide, by decide⟩
    · exact ⟨{1,5,7}, by decide, by decide⟩
  have h1 := raise h0 (w := 11) (by decide) (by decide)
  have h2 := raise h1 (w := 15) (by decide) (by decide)
  have h3 := raise h2 (w := 21) (by decide) (by decide)
  have h4 := raise h3 (w := 33) (by decide) (by decide)
  have h5 := raise h4 (w := 35) (by decide) (by decide)
  have h6 := raise h5 (w := 55) (by decide) (by decide)
  have h7 := raise h6 (w := 77) (by decide) (by decide)
  have h8 := raise h7 (w := 105) (by decide) (by decide)
  have h9 := raise h8 (w := 165) (by decide) (by decide)
  have h10 := raise h9 (w := 231) (by decide) (by decide)
  have h11 := raise h10 (w := 385) (by decide) (by decide)
  simp only [coeff, Bool.false_eq_true, if_false] at hc
  by_cases h : 3 ≤ a ∧ a ≤ 1146
  · exact h11 a h.1 h.2
  have : a = 0 ∨ a = 1 ∨ a = 1148 ∨ a = 1149 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨smallSet.erase 1, Finset.erase_subset _ _, by decide⟩
  · exact ⟨smallSet, Finset.Subset.refl _, by decide⟩

private def block (c : ℕ × Bool) : Finset ℕ :=
  (if c.2 then ({1155} : Finset ℕ) else smallSet).image (fun y => y*c.1)

private lemma block_pick {w a : ℕ} {b : Bool} (hw : 0 < w) (ha : coeff b a) :
    pick (block (w,b)) (a*w) := by
  cases b
  · obtain ⟨U,hU,hs⟩ := pick1155 ha
    refine ⟨U.image (fun y => y*w), Finset.image_subset_image hU, ?_⟩
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hw h),
      ← Finset.sum_mul, hs]
  · simp only [coeff, if_true] at ha
    rcases ha with rfl | rfl
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1155*w}, by simp [block], by simp⟩

private lemma block_item {v x : ℕ} {b : Bool} (hx : x ∈ block (v,b)) :
    ∃ a, a ∣ 1155 ∧ x = a*v ∧ (b = true ↔ a = 1155) := by
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
  refine ⟨a,?_,he.symm,?_⟩
  · cases b
    · have hm : a ∈ smallSet := ha
      exact (show ∀ z ∈ smallSet, z ∣ 1155 by decide) _ hm
    · have hm : a ∈ ({1155} : Finset ℕ) := ha
      rw [Finset.mem_singleton.mp hm]
  · cases b
    · have hm : a ∈ smallSet := ha
      exact iff_of_false (by decide) (fun h => (show 1155 ∉ smallSet by decide) (h ▸ hm))
    · have hm : a ∈ ({1155} : Finset ℕ) := ha
      exact iff_of_true rfl (Finset.mem_singleton.mp hm)

private lemma block_unique {M x : ℕ} {u v : ℕ × Bool}
    (hM : Nat.Coprime M 1155) (hu : u.1 ∣ M) (hv : v.1 ∣ M)
    (hx : x ∈ block u) (hy : x ∈ block v) : u = v := by
  obtain ⟨w,b⟩ := u
  obtain ⟨z,c⟩ := v
  obtain ⟨i,hi,hix,hb⟩ := block_item hx
  obtain ⟨j,hj,hjx,hc⟩ := block_item hy
  have ht : i*w = j*z := hix.symm.trans hjx
  have ew : w = z := by
    apply Nat.dvd_antisymm
    · apply (hM.of_dvd hu hj).dvd_of_dvd_mul_left
      rw [← ht]
      exact dvd_mul_left _ _
    · apply (hM.of_dvd hv hi).dvd_of_dvd_mul_left
      rw [ht]
      exact dvd_mul_left _ _
  subst z
  have hp : 0 < M := by
    by_contra! hn
    have : M = 0 := by omega
    subst M
    exact (show ¬Nat.Coprime 0 1155 by decide) hM
  have hij := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hu hp) ht
  subst j
  have : b = c := by cases b <;> cases c <;> simp_all
  exact congrArg (fun k => (w,k)) this

private def legal (M : ℕ) (w : ℕ × Bool) : Prop :=
  w.1 ∣ M ∧ (w.2 = true → w.1 ≠ M)

private lemma block_ok {M w x : ℕ} {b : Bool} (hp : 0 < M)
    (hw : legal M (w,b)) (hx : x ∈ block (w,b)) :
    x ∈ (1155*M).properDivisors := by
  obtain ⟨a,ha,hx,hb⟩ := block_item hx
  subst x
  refine Nat.mem_properDivisors.mpr ⟨mul_dvd_mul ha hw.1, ?_⟩
  have wle : w ≤ M := Nat.le_of_dvd hp hw.1
  have ale : a ≤ 1155 := Nat.le_of_dvd (by decide) ha
  by_cases e : a = 1155
  · have hne : w ≠ M := hw.2 (hb.mpr e)
    subst a
    exact Nat.mul_lt_mul_of_pos_left (show w < M by omega) (by decide)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left a wle)
      (Nat.mul_lt_mul_of_pos_right (show a < 1155 by omega) hp)

private lemma sound {M : ℕ} (hp : 0 < M) (hM : Nat.Coprime M 1155) :
    ∀ (ws : List (ℕ × Bool)) (x : ℕ), ws.Nodup →
      (∀ c ∈ ws, legal M c) → draws ws x →
        ∃ U ⊆ (1155*M).properDivisors, (∑ d ∈ U, d) = x ∧
          ∀ d ∈ U, ∃ c ∈ ws, d ∈ block c := by
  intro ws
  induction ws with
  | nil =>
    intro x _ _ hx
    rw [draws] at hx
    exact ⟨∅, by simp, by simp [hx], by simp⟩
  | cons c ws ih =>
    obtain ⟨w,b⟩ := c
    intro x hn hl hx
    have hw := hl (w,b) (by simp)
    have hw' : 0 < w := Nat.pos_of_dvd_of_pos hw.1 hp
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    rw [draws] at hx
    obtain ⟨a,r,ha,hr,rfl⟩ := hx
    obtain ⟨U,hU,hUs⟩ := block_pick hw' ha
    obtain ⟨V,hV,hVs,hmem⟩ := ih r hnd (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hr
    have hdis : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro d hu hv
      obtain ⟨c,hc,hd⟩ := hmem d hv
      have eq := block_unique hM hw.1 (hl c (List.mem_cons_of_mem _ hc)).1 (hU hu) hd
      exact hnot (eq.symm ▸ hc)
    refine ⟨U ∪ V, Finset.union_subset (fun _ hh => block_ok hp hw (hU hh)) hV,
      by rw [Finset.sum_union hdis, hUs, hVs], ?_⟩
    intro d hd
    rcases Finset.mem_union.mp hd with hh | hh
    · exact ⟨(w,b), by simp, hU hh⟩
    · obtain ⟨c,hc,h⟩ := hmem d hh
      exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

private def fits (M : ℕ) (v : ℕ × Bool) : Bool :=
  decide (v.1 ∣ M ∧ (v.2 = true → v.1 ≠ M))

private def certify (E M S : ℕ) :
    ℕ → List (ℕ × Bool) → List (ℕ × Bool) → Bool
  | T, used, [] => decide (T+1155*M = S) && decide used.Nodup && used.all (fits M)
  | T, used, (w,true)::next =>
      decide (2*E+1155*w ≤ T+1) && certify E M S (T+1155*w) ((w,true)::used) next
  | T, used, (w,false)::next =>
      decide (0 < w ∧ 2*E+2*w ≤ T+1) && certify E M S (T+1149*w) ((w,false)::used) next

private lemma certified {E M S : ℕ} (hp : 0 < M) (hM : Nat.Coprime M 1155)
    (next : List (ℕ × Bool)) {T : ℕ} {used : List (ℕ × Bool)}
    (h : certify E M S T used next = true) (b : band E T used) :
    ∀ x, E ≤ x → x + E + 1155*M ≤ S → pick (1155*M).properDivisors x := by
  induction next generalizing T used with
  | nil =>
    simp only [certify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, fits] at h
    intro x hl hu
    obtain ⟨U,hU,hx,_⟩ := sound hp hM used x h.1.2 h.2 (b x hl (by omega))
    exact ⟨U,hU,hx⟩
  | cons c cs ih =>
    obtain ⟨w,flag⟩ := c
    cases flag <;> simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
    · exact ih h.2 (band_proper b h.1.1 h.1.2)
    · exact ih h.2 (band_top b h.1)

private def layout (p q : ℕ) : ℕ → ℕ → List (ℕ × Bool)
  | 1, 1 => [(1,true), (p,true), (q,true), (p*q,false)]
  | 1, 2 => [(1,true), (p,true), (q,true), (p*q,false), (q^2,false), (p*q,true), (q^2,true), (p*q^2,false)]
  | 2, 1 => [(1,true), (p,true), (q,true), (p^2,false), (p*q,false), (p^2,true), (p*q,true), (p^2*q,false)]
  | _, _ => []

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def testBase (p q i j : ℕ) : Bool :=
  certify (edge p) (p^i*q^j) (2304*sigmaPE p i*sigmaPE q j)
    (1149*(1+p+q)) (start p q) (layout p q i j)

private def frontier (p i j q n : ℕ) : Bool :=
  (List.range n).all fun u => testBase p (q+u) i j

private lemma obtain_frontier {p q i j a n : ℕ} (hl : a ≤ q) (hr : q < a+n)
    (h : frontier p i j a n = true) : testBase p q i j = true := by
  rw [frontier, List.all_eq_true] at h
  simpa only [Nat.add_sub_of_le hl] using h (q-a) (List.mem_range.mpr (by omega))

private lemma interval_1155 {p q i j : ℕ} (hp : 1151 ≤ p)
    (hp' : p ≤ 1459) (hpq : p + 2 ≤ q) (hq : q ≤ 1800)
    (hM : Nat.Coprime (p^i*q^j) 1155) (hb : testBase p q i j = true) :
    ∀ x, edge p ≤ x →
      x + edge p + 1155 * (p^i*q^j) ≤ 2304 * sigmaPE p i * sigmaPE q j →
        pick (1155 * (p^i*q^j)).properDivisors x := by
  have hpos : 0 < p^i*q^j := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  exact certified hpos hM (layout p q i j) hb (band_init hp hp' hpq hq)

private lemma near {p A b : ℕ} (hp : 1151 ≤ p) (hd : 1155*p ∣ A)
    (ha : 0 < A) (hb : b < 245000) :
    ∃ x, x ≤ b ∧ b ≤ x + 2*p ∧ pick A.properDivisors x := by
  have hl := Nat.mod_lt b (show 0 < p by omega)
  have he := Nat.div_add_mod b p
  have he' := Nat.mul_le_mul_right (b/p) hp
  let k := if b/p = 2 then 1 else b/p
  have h : k*p ≤ b ∧ b ≤ k*p + 2*p ∧ coeff false k := by
    rw [Nat.mul_comm k]
    simp only [coeff, Bool.false_eq_true, if_false]
    unfold k
    split
    · rename_i h
      rw [h] at he
      omega
    · omega
  obtain ⟨U,hU,hu⟩ := block_pick (show 0 < p by omega) h.2.2
  refine ⟨k*p,h.1,h.2.1,U,?_,hu⟩
  intro d hm
  have hx := block_ok (M := p) (show 0 < p by omega)
    (show legal _ (p,false) by simp [legal]) (hU hm)
  obtain ⟨h₁,h₂⟩ := Nat.mem_properDivisors.mp hx
  exact Nat.mem_properDivisors.mpr ⟨h₁.trans hd, lt_of_lt_of_le h₂ (Nat.le_of_dvd ha hd)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Divisor intervals, complement and tail-test lemmas adapted from s199
-- (building on s185, s188 and bdolan02's PRs 235310 and 235023).

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

private def PP (A : ℕ) : Prop :=
  ∀ t, 245000 ≤ t → t + 245000 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private lemma half_core {A q B : ℕ} (hA : 2435089965 ≤ A) (hP0 : 1155 * 1451 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2903 * q + 489999 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 490000 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 245000 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 245000) q
  have hml := Nat.mod_lt (t - 245000) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 245000 ≤ a ∧ a ≤ 2903 * q + 244999 ∧
      (b < 245000 → pick B.properDivisors b) ∧ q * b + 245000 ≤ t := by
    by_cases hsmall : (t - 245000) / q < 245000
    · obtain ⟨x, hx, hgap, hx'⟩ := near (p := 1451) (A := B) (by decide)
        (dvd_trans hP0 hAB) (by omega) hsmall
      have hi := Nat.mul_le_mul_left q hgap
      have hk := Nat.mul_le_mul_left q hx
      rw [Nat.mul_add, Nat.mul_comm q (2 * 1451)] at hi
      exact ⟨t - q*x, x, by omega, by omega, by omega, fun _ => hx', by omega⟩
    · exact ⟨245000 + (t - 245000) % q, (t - 245000) / q, by omega, by omega,
        by omega, fun h => (hsmall h).elim, by omega⟩
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 245000 with hb | hb
    · exact hbb hb
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 245000 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 2435089965 ≤ A) (hP0 : 1155 * 1451 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2903 * q + 489999 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 490000 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1980/1000 -/

-- The same lower estimate for the divisor sum already permits growth at 311.
private lemma grow' {A q : ℕ} (hA : 2435089965 ≤ A) (hP0 : 1155 * 1451 ∣ A) (hP : PP A)
    (hr : 1980 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 311 ≤ q)
    (h1 : 2903 * q + 489999 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1980 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 490000 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1980 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 311 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 2435089965 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1980 * A) = 1980 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1980 * (A * q ^ e) = (1980 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2435089965 ≤ A) (hP0 : 1155 * 1451 ∣ A) (hP : PP A)
    (hr : 1980 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 311 ≤ q) (hs : 2963 * q + 501000 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1980 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 2963 * QB + 501000 ≤ M + 2963) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 2963 * q + 501000 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega


private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega


private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
-- Use the s223 product sieve with one word for the product of primes up to 47.
private def nlt (a b : ℕ) : Bool := Nat.blt a b

private def nle (a b : ℕ) : Bool := Nat.ble a b

private def neq (a b : ℕ) : Bool := Nat.beq a b

private def nne (a b : ℕ) : Bool := !Nat.beq a b

private lemma nlt_eq (a b : ℕ) : nlt a b = decide (a < b) := by
  unfold nlt; rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

private lemma nle_eq (a b : ℕ) : nle a b = decide (a ≤ b) := by
  unfold nle; rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

private lemma neq_eq (a b : ℕ) : neq a b = (a == b) := by
  unfold neq; rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

private lemma nne_eq (a b : ℕ) : nne a b = (a != b) := by
  unfold nne; rw [bne, ← neq_eq]; rfl

private def svL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def svP : ℕ := 614889782588491410

private lemma svP_eq : svP = svL.prod := by decide +kernel

private lemma svL_le : svL.all (fun a => decide (0 < a) && decide (a ≤ 47)) = true := by decide +kernel

private def sv (q : ℕ) : Bool :=
  (nlt 47 q && nne (Nat.gcd q svP) 1) ||
  (nle q 47 && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0))

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  have h1 : (nlt 47 q && nne (Nat.gcd q svP) 1) = false := by
    rw [nlt_eq, nne_eq]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨hlt, hg⟩ := hc
    have hgq : Nat.gcd q svP = q := by
      rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q svP) with h | h
      · exact absurd h hg
      · exact h
    have hdv : q ∣ svL.prod := by
      have := Nat.gcd_dvd_right q svP
      rw [hgq, svP_eq] at this
      exact this
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdv
    have ha2 := List.all_eq_true.mp svL_le a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2
    have := Nat.le_of_dvd ha2.1 hqa
    omega
  have h2 : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0) = false := by
    simp only [nlt_eq, neq_eq]
    rw [List.any_eq_false]
    intro d hd hc
    have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hdq', hm⟩ := hc
    have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
    rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega
  unfold sv
  rw [h1, h2]
  simp


/- It suffices to certify the size of the excess independently of the
interval construction. For a last prime with exponent one, the smallest
positive excess is the positive representative of S modulo 2A-S.
If the last prime needed to reach it is composite we gain a full step. -/
private def bad (x : ℕ) : Bool := nlt x 245000 && nlt 0 x

private def gtest (num den : ℕ) : Bool :=
  nle (2 * den) num || nle 245000 (Nat.gcd num (2 * den))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))


private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) S || nlt cap lo || nlt ((2 * A - 1) / d) lo ||
  ((nle 245000 ((S - 1) % d + 1) || nle (cap * d + 245000) S ||
      (nle 245000 d && sv ((S - 1) / d))) &&
    (neq (S % d) 0 || nlt (S / d + 1) lo ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den =>
      (!sv q && (nlt cap (q ^ (j + 1)) || nle (num * tN q j) (2 * den * tD q j))) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def jmp (lo num den : ℕ) : ℕ := max lo (2 * ((num / (2 * den - num) + 1) / 2) + 1)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den



private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N


private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := Nat.le_self_pow hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (Nat.le_self_pow he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := Nat.mul_le_mul k2 (k1.trans hM)


private def Enough (N : ℕ) : Prop := 2 * N + 245000 ≤ ∑ d ∈ N.divisors, d

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 245000 ≤ g → N.Abundant → Enough N
  | 0, lo, A, N, g, h, hg1, hg2, hgm, hab => by
    obtain ⟨r, f, rfl, hr, -, hrA, -⟩ := h
    have c := carry (e := f) hr hrA hg1 hg2
    have hN : 0 < A * r ^ f := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hab
      simp [Nat.Abundant] at hab
    have hs := sum_div_split hN
    unfold Nat.Abundant at hab
    have hdiv := Nat.dvd_sub c.1 c.2
    have h := Nat.le_of_dvd (show 0 < (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f) by omega) hdiv
    unfold Enough
    omega
  | k + 1, lo, A, N, g, h, hg1, hg2, hgm, hab => by
    obtain ⟨q, e, hq, -, hqA, -, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht c.1 c.2 hgm hab

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := Nat.mul_lt_mul_of_pos_left K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact Nat.mul_le_mul_left S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := Nat.pow_le_pow_right hr hfF
      omega
    · rcases Nat.eq_or_lt_of_le hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr : r.Prime) (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨hE, hF⟩
  · omega
  · omega
  · omega
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← Nat.mul_add, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := Nat.mul_pos (by omega) hd0
  rcases Nat.lt_or_ge f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    have h1 : r ≤ (S - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
    have h2 := Nat.mod_add_div (S - 1) d
    have h3 := Nat.mul_le_mul_right d h1
    rw [Nat.mul_comm d ((S - 1) / d)] at h2
    have hbound : 245000 ≤ gap := by
      rcases hE with (ha | hb) | ⟨hd, hc⟩
      · omega
      · have := Nat.mul_le_mul_right d hcap
        omega
      · have hne : r ≠ (S - 1) / d := by
          intro he
          rw [← he, sv_false hr] at hc
          contradiction
        have := Nat.mul_le_mul_right d (show r + 1 ≤ (S - 1) / d by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    simp [bad, nlt_eq, not_lt_of_ge hbound]
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := Nat.mod_lt S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := Nat.mul_le_mul_right d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [Nat.mul_comm d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [Nat.mul_comm d r, Nat.mul_add, Nat.mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left c1
      have := Nat.lt_of_mul_lt_mul_left c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 0 < A)
    (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    Enough (A * r ^ f) := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hNpos : 0 < A * r ^ f := Nat.mul_pos hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := Nat.mul_le_mul_left A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold Nat.Deficient at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := Nat.mul_pos hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [Nat.mem_properDivisors]
      have k1 : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hr2
      refine ⟨Nat.mul_dvd_mul_left A (dvd_pow_self r (by omega)), ?_⟩
      have := Nat.mul_le_mul_left A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold Nat.Deficient at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  have hbad := leaf_bad hr hr2 hlo hf hcap (by omega) K1 K2 hok
  unfold Enough
  rw [hσN]
  by_contra! hx
  have hg : bad ((∑ d ∈ A.divisors, d) * sigmaPE r f - 2 * (A * r ^ f)) = true := by
    simp only [bad, nlt_eq, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [hbad] at hg
  contradiction

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact Nat.mul_pos (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := Nat.mul_le_mul_left _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (Nat.lt_of_mul_lt_mul_right k3).le

/- Apply the ratio bound directly to the remaining factors, before proving
the subset sum interval for any enlarged product. -/
private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega


private lemma jmp_props {lo num den : ℕ} (hodd : lo % 2 = 1) :
    lo ≤ jmp lo num den ∧ jmp lo num den % 2 = 1 ∧
    ∀ q, q % 2 = 1 → lo ≤ q → q < jmp lo num den → q ≤ num / (2 * den - num) := by
  unfold jmp
  generalize num / (2 * den - num) = t
  rcases le_total lo (2 * ((t + 1) / 2) + 1) with h | h
  · rw [max_eq_right h]; exact ⟨h, by omega, fun q h1 h2 h3 => by omega⟩
  · rw [max_eq_left h]; exact ⟨le_rfl, hodd, fun q h1 h2 h3 => by omega⟩

private lemma jmp_nd {A q S : ℕ} (hS : S < 2 * A) (h : q ≤ S / (2 * A - S)) :
    2 * (A * q) ≤ S * (q + 1) := by
  have hpos : 0 < 2 * A - S := by omega
  have h1 := (Nat.le_div_iff_mul_le hpos).mp h
  obtain ⟨d, hd⟩ : ∃ d, 2 * A = S + d := ⟨2 * A - S, by omega⟩
  rw [show 2 * A - S = d by omega] at h1
  have e1 : 2 * (A * q) = S * q + q * d := by rw [← mul_assoc, hd]; ring
  have e2 : S * (q + 1) = S * q + S := by ring
  rw [e1, e2]
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 0 < A → 3 ≤ lo →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → Enough N := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hQ hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hr hrA hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hQ hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, Nat.mul_div_cancel_left _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (Nat.le_self_pow (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 0 < A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        Enough N := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at hg
        rcases hg with hg | hgm
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht'
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hab
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (by omega) (by omega) hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → Enough N := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → Enough N := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, decide_eq_true_eq] at h
        rcases h with ⟨-, h | hc⟩ | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at h
    have hAdv : A ∣ N := Dvd.dvd.trans (dvd_mul_right A (q ^ e)) hdvN
    have hAlt : A < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right A hpos) hltN
    by_cases hA2 : 2 * A ≤ ∑ d ∈ A.divisors, d
    · exact (nd_contra hdef hAdv hAlt hA2).elim
    rcases h with h | h
    · exact absurd h hA2
    obtain ⟨hj1, hj2, hj3⟩ := jmp_props (num := ∑ d ∈ A.divisors, d) (den := A) hodd
    by_cases hqj : q < jmp lo (∑ d ∈ A.divisors, d) A
    · exfalso
      have hq1 := jmp_nd (by omega) (hj3 q hqodd hqlo hqj)
      have hσ1 := sig_mul_pow hq hqA 1
      rw [pow_one, sigmaPE_one] at hσ1
      have hd1 : A * q ∣ N := Dvd.dvd.trans (Nat.mul_dvd_mul_left A (dvd_pow_self q he.ne')) hdvN
      have hl1 : A * q < N := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.le_self_pow he.ne' q)) hltN
      exact nd_contra hdef hd1 hl1 (by rw [hσ1]; exact hq1)
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

private lemma nd1155 {r : ℕ} (hr : r.Prime) (h : 11 < r) : ¬ r ∣ 1155 := by
  change ¬ r ∣ 3^1 * 5^1 * 7^1 * 11^1
  exact ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_pow hr (by norm_num) (by omega))
    (ndvd_pow hr (by norm_num) (by omega))) (ndvd_pow hr (by norm_num) (by omega)))
    (ndvd_pow hr (by norm_num) (by omega))

private lemma sigma1155 : ∑ d ∈ (1155 : ℕ).divisors, d = 2304 := by
  rw [show (1155 : ℕ) = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num]
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ 1 * 7 ^ 1) (q := 11) (by decide) (by decide) 1,
      sig_mul_pow (A := 3 ^ 1 * 5 ^ 1) (q := 7) (by decide) (by decide) 1,
      sig_mul_pow (A := 3 ^ 1) (q := 5) (by decide) (by decide) 1,
      sum_divisors_prime_pow_eq_sigmaPE (p := 3) (by decide)]
  decide

private lemma bridge {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : 1151 ≤ p) (hu : p ≤ 1459) (hpq : p + 2 ≤ q) (hq' : q ≤ 1800)
    (hc : testBase p q i j = true) :
    PP (1155 * p^i * q^j) ∧
    1980 * (1155 * p^i * q^j) ≤ 1000 * ∑ d ∈ (1155 * p^i * q^j).divisors, d := by
  have h0 := nd1155 hp (by omega)
  have h1 := nd1155 hq (by omega)
  have h2 : ¬ q ∣ 1155 * p^i := ndvd_mul2 hq h1 (ndvd_pow hq hp (by omega))
  have hM := ((hp.coprime_iff_not_dvd.mpr h0).pow_left i).mul_left
    ((hq.coprime_iff_not_dvd.mpr h1).pow_left j)
  unfold PP
  rw [sig_mul_pow hq h2 j, sig_mul_pow hp h0 i, sigma1155]
  constructor
  · intro x hx hx'
    rw [Nat.mul_assoc] at hx' ⊢
    apply interval_1155 hl hu hpq hq' hM hc
    · exact le_trans (show edge p ≤ 245000 by unfold edge; omega) hx
    · exact le_trans (Nat.add_le_add (Nat.add_le_add le_rfl (show edge p ≤ 245000 by unfold edge; omega)) le_rfl) hx'
  · have h := Nat.mul_le_mul (sigmaPE_ge_pow p i) (sigmaPE_ge_pow q j)
    ring_nf at h ⊢
    omega



set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
private theorem cert_1_1 : frontier 1451 1 1 1453 348 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
private theorem cert_1_2 : frontier 1451 1 2 1453 348 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
private theorem cert_2_1 : frontier 1451 2 1 1453 348 = true := by decide +kernel

private theorem base_frontier {q i j : ℕ} (hlo : 1453 ≤ q) (hhi : q < 1801)
    (hi : 0 < i) (hj : 0 < j) (he : i + j ≤ 3) : testBase 1451 q i j = true := by
  apply obtain_frontier (a := 1453) (n := 348) hlo hhi
  have h : i = 1 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cert_1_1
  · exact cert_1_2
  · exact cert_2_1

private lemma between_1155 {i q : ℕ} (_hq : q.Prime)
    (ht : ∀ l ≤ q, ∃ N, tailC 2 l (1155 * 1451 ^ i) N ∧ N.Abundant) : q < 1801 := by
  have hbound : q < 1801 := by
    by_contra! hl
    obtain ⟨N, hN, hab⟩ := ht 1801 hl
    refine ab_cut hN (by positivity) (by decide) ?_ hab
    rw [sig_mul_pow (q := 1451) (by norm_num) (by decide) i, sigma1155,
      show tN 1801 2 = 5861201415 by decide, show tD 1801 2 = 5851454400 by decide]
    have h : sigmaPE 1451 i * 1450 ≤ 1451 ^ i * 1451 :=
      sig_ratio (l := 1451) i (by decide) (by decide)
    have hnum : ∀ x y : ℕ, x * 1450 ≤ y * 1451 →
        2304 * x * 5861201415 ≤ 2 * (1155 * y) * 5851454400 := by
      intro x y hxy
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1450)
      calc 2304 * x * 5861201415 * 1450 = (x * 1450) * (2304 * 5861201415) := by ring
        _ ≤ (y * 1451) * (2304 * 5861201415) := Nat.mul_le_mul_right _ hxy
        _ = y * (1451 * 2304 * 5861201415) := by ring
        _ ≤ y * (2310 * 1450 * 5851454400) := Nat.mul_le_mul_left _ (by decide)
        _ = 2 * (1155 * y) * 5851454400 * 1450 := by ring
    exact hnum _ _ h
  exact hbound


private lemma exponents_1155 {i q j r k s l : ℕ}
    (hl : 1453 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hk : 0 < k) (hl' : 0 < l)
    (h : 1155 * 1451^i * q^j * r^k * s^l < 10^21) :
    i + j ≤ 3 := by
  by_contra! he
  have hh : 10^21 ≤ 1155 * 1451^6 := by decide
  have hi := le_trans hh (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right
    (by decide : 0 < 1451) (show 6 ≤ i+j+k+l by omega)))
  simp only [pow_add, ← mul_assoc] at hi
  have hu : 1155 * 1451^i * 1451^j * 1451^k * 1451^l ≤
      1155 * 1451^i * q^j * r^k * s^l := by gcongr <;> omega
  exact (not_lt_of_ge (le_trans hi hu)) h

private lemma middle {i q j N : ℕ} (hq : q.Prime) (lq : 1453 ≤ q)
    (ht : tailC 1 10000 (1155 * 1451^i * q^j) N) (hab : N.Abundant) : False := by
  have hp : Nat.Prime 1451 := by norm_num
  have qa : ¬ q ∣ 1155 * 1451^i := ndvd_mul2 hq (nd1155 hq (by omega)) (ndvd_pow hq hp (by omega))
  refine ab_cut ht (by have : 0 < q := hq.pos; positivity) (by decide) ?_ hab
  rw [sig_mul_pow hq qa j, sig_mul_pow hp (by decide) i, sigma1155,
      show tN 10000 1 = 100020000 by decide, show tD 10000 1 = 99999999 by decide]
  have h1 := sig_ratio (q := 1451) (l := 1151) i (by decide) (by decide)
  have h2 := sig_ratio (q := q) (l := 1153) j (by decide) (by omega)
  have h := Nat.mul_le_mul h1 h2
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (1151-1 : ℕ)*(1153-1))
  calc
    _ = (sigmaPE 1451 i * (1151-1) * (sigmaPE q j * (1153-1))) *
        (2304 * 100020000) := by ring
    _ ≤ (1451^i * 1151 * (q^j * 1153)) * (2304 * 100020000) := Nat.mul_le_mul_right _ h
    _ = (1451^i * q^j) * (1151 * 1153 * 2304 * 100020000) := by ring
    _ ≤ (1451^i * q^j) * (2 * 1155 * 99999999 * ((1151-1) * (1153-1))) :=
      Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring

private def tail_test (i : ℕ) := gBB 2 1453 ((10^21-1)/(1155*1451^i))
    (2304 * sigmaPE 1451 i) (1155*1451^i)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private theorem tail_1 : tail_test 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private theorem tail_2 : tail_test 2 = true := by decide +kernel

private lemma tail_cert {i : ℕ} (hi : 0 < i) (hi' : i < 3) : tail_test i = true := by
  interval_cases i
  · exact tail_1
  · exact tail_2

private lemma last_stages {i q j r k s l : ℕ}
    (hi : 0 < i) (hq : q.Prime) (lq : 1453 ≤ q) (hj : 0 < j)
    (hr : r.Prime) (lr : q+2 ≤ r) (hk : 0 < k)
    (hs : s.Prime) (ls : r+2 ≤ s) (hl : 0 < l)
    (hsmall : 1155 * 1451^i * q^j * r^k * s^l < 10^21)
    (hw : (1155 * 1451^i * q^j * r^k * s^l).Weird)
    (hd : ∀ z ∈ (1155 * 1451^i * q^j * r^k * s^l).properDivisors, z.Deficient) :
    False := by
  let A := 1155 * 1451^i
  let N := A * q^j * r^k * s^l
  have hp : Nat.Prime 1451 := by norm_num
  have sq : 1453 ≤ q := by omega
  have sa : ∑ d ∈ A.divisors, d = 2304 * sigmaPE 1451 i := by
    dsimp only [A]
    rw [sig_mul_pow hp (by decide) i, sigma1155]
  have qa : ¬ q ∣ A := ndvd_mul2 hq (nd1155 hq (by omega)) (ndvd_pow hq hp (by omega))
  have ra : ¬ r ∣ A * q^j := ndvd_mul2 hr (ndvd_mul2 hr (nd1155 hr (by omega))
    (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega))
  have sd : ¬ s ∣ A * q^j * r^k := ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs
    (nd1155 hs (by omega)) (ndvd_pow hs hp (by omega)))
    (ndvd_pow hs hq (by omega))) (ndvd_pow hs hr (by omega))
  have tail : ∀ x ≤ r, tailC 1 x (A * q^j) N := by
    intro x hx
    exact ⟨r, k, hr, hx, ra, hk, s, l, rfl, hs, ls, sd, hl⟩
  have chain : ∀ x ≤ q, tailC 2 x A N :=
    fun _ hx => ⟨q, j, hq, hx, qa, hj, tail _ lr⟩
  have hbound := between_1155 (i := i) hq (fun x hx => ⟨N, chain x hx, hw.1⟩)
  have hexp := exponents_1155 sq lr ls hk hl hsmall
  have base := bridge hp hq (by decide) (by decide) sq (by omega)
    (base_frontier lq hbound hi hj hexp)
  have a1 : 1451 ≤ 1451^i := Nat.le_self_pow hi.ne' _
  have a2 : q ≤ q^j := Nat.le_self_pow hj.ne' _
  have a3 : r ≤ r^k := Nat.le_self_pow hk.ne' _
  have a4 : s ≤ s^l := Nat.le_self_pow hl.ne' _
  have le1 : 2435089965 ≤ A * q^j := Nat.mul_le_mul (Nat.mul_le_mul_left 1155 a1) (sq.trans a2)
  have le2 : 3543055899075 ≤ A * q^j * r^k := Nat.mul_le_mul le1 (by omega : 1455 ≤ r^k)
  have da : 1155 * 1451 ∣ A := Nat.mul_dvd_mul_left 1155 (dvd_pow_self _ hi.ne')
  change A * q^j * r^k * s^l < 10^21 at hsmall
  have smallr : r < 10000 := by
    by_contra! h
    exact middle (i := i) (j := j) hq sq (tail _ h) hw.1
  have cap2 : A * q^j * r^k * s^1 < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ a4) hsmall
  have g1 := grow le1 (da.mul_right _) base.1 base.2 hr ra (by omega)
    (by omega : 2963 * r + 501000 ≤ A * q^j) k
  have g2 := grow (show 2435089965 ≤ A * q^j * r^k by omega) ((da.mul_right _).mul_right _)
    g1.1 g1.2 hs sd (by omega) (size_ok 282242232 cap2 le2 (by decide) (by decide)) l
  have hx : Enough N := by
    have hc := tail_cert hi (by omega : i < 3)
    unfold tail_test at hc
    rw [← sa] at hc
    exact gBB_sound 2 1453 _ A N hc (chain _ lq)
      (Nat.div_le_div_right (Nat.le_sub_one_of_lt hsmall))
      (by unfold A; have : 0 < q := hq.pos; positivity) (by decide) (by decide) hw.1 hd
  have hn : 245000 ≤ N := le_trans (by omega : 245000 ≤ A * q^j * r^k)
    (Nat.le_mul_of_pos_right _ (by omega : 0 < s^l))
  unfold Enough at hx
  have hPP : PP N := g2.1
  obtain ⟨V, hV, hv⟩ := hPP ((∑ d ∈ N.divisors, d) - 2 * N) (by omega) (by omega)
  exact hw.2 (pseudoperfect_of_complement (n := N) (by omega : 0 < N) (by omega) hV hv)

end OddWeirdNv1617

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H2]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a, b⟩, _ | ⟨⟨c, d⟩, _ | ⟨⟨e, f⟩, _ | ⟨⟨g, h⟩, _ | ⟨⟨u, i⟩, ⟨xx, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, -, hd⟩, ⟨-, rfl, -, hf⟩, ⟨-, rfl, -, hh⟩,
    ⟨-, rfl, hi⟩⟩ := hs
  subst hb hd hf hh
  rcases ys with _ | ⟨⟨q, j⟩, _ | ⟨⟨r, k⟩, _ | ⟨⟨s, l⟩, ⟨yx, ys⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨lq, -, hq, -, hj, lr, -, hr, -, hk, ls, -, hs, -, hl, -⟩ := ht
  have heq : (([(3, 1), (5, 1), (7, 1), (11, 1), (1451, i)] ++
      [(q, j), (r, k), (s, l)] : List (ℕ × ℕ)).map fun (a, b) => a ^ b).prod =
      1155 * 1451^i * q^j * r^k * s^l := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [heq]
  exact OddWeirdNv1617.last_stages hi hq lq hj hr lr hk hs ls hl

