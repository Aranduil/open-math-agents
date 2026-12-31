import OMAStatements.S_oeis_a327345

-- Reduction oeis-a327345.R2 of oeis-a327345
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a327345_R2

open OMA.S_oeis_a327345

/-!
# A four-coordinate obstruction for the Markoff tree

Source https://oeis.org/A327345 and the ordered rows of the imported
statement. For the two numerical targets see Z. Fang, J. Li, W. Liao,
Z. Lu and Q. Tang, On the Markov Uniqueness Conjecture, Theorem 1.1,
https://hexagonmath.org/pdf/2612.05259v5#page=2. All three steps are
explicit hypotheses. This file uses no height estimate as a theorem.

* Recover each parent and prove unique positions for full triples.
  Conversely descend every strictly ordered positive solution to the root.
* Two different triples with a common maximum m interlace. In the order
  a < c < d < b < m, write t = ab - cd and F = a² + b² - c² - d².
  Then t > 0, F = 3mt, and m²t = (bc - ad)(bd - ac).
* Eliminate m. The resulting equation F² = 9t(bc - ad)(bd - ac) together
  with F > 6abt reconstructs an integer m. This last integrality step
  prevents false positives from rational solutions.
* The upper and lower height estimates leave a finite region of the
  four-coordinate surface. The reduction proves equivalence, including
  the converse from injectivity to all three steps.
-/

/-- Both children can be treated by keeping one of the two small
coordinates and mutating the other. -/
theorem mutation {x y z : ℕ} (hx : 0 < x) (hxz : x < z) (hyz : y < z)
    (eq : x^2 + y^2 + z^2 = 3*x*y*z) :
    0 < x ∧ x < z ∧ z < 3*x*z-y ∧
    x^2 + z^2 + (3*x*z-y)^2 = 3*x*z*(3*x*z-y) ∧ 2*x*z < 3*x*z-y := by
  have he : z ≤ x*z := Nat.le_mul_of_pos_left _ hx
  have h0 : y < x*z := hyz.trans_le he
  have h1 : 3*x*z-y+y = 3*x*z := Nat.sub_add_cancel (by nlinarith)
  have h2 : 2*x*z < 3*x*z-y := by nlinarith
  refine ⟨hx,hxz,by nlinarith,?_,h2⟩
  have e1 := congrArg (fun t : ℕ => t * y) h1
  have e2 := congrArg (fun t : ℕ => t * (3*x*z-y)) h1
  nlinarith only [eq, e1, e2]

theorem in_tree {k x y z : ℕ} (h : (x,y,z) ∈ tripleRow k) :
    0 < x ∧ x < y ∧ y < z ∧ x^2 + y^2 + z^2 = 3*x*y*z ∧ 2*x*y < z := by
  induction k generalizing x y z with
  | zero =>
    simp only [tripleRow, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    decide
  | succ k ih =>
    rw [tripleRow] at h
    obtain ⟨⟨a,b,c⟩, ht, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨ha, hab, hbc, eq, _⟩ := ih ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact mutation (by omega) hbc (by omega) (by nlinarith)
    · exact mutation ha (by omega) hbc eq

/-- The parent of either child can be read by the other Vieta mutation
and sorting the two old entries. -/
theorem recover {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    {a b c : ℕ} (hc : (a,b,c) ∈ [(y,z,3*y*z-x), (x,z,3*x*z-y)]) :
    (min a (3*a*b-c), max a (3*a*b-c), b) = (x,y,z) := by
  have e1 : x ≤ 3*y*z := by
    apply le_trans (hxy.le.trans hyz.le)
    exact Nat.le_mul_of_pos_left _ (by omega)
  have e2 : y ≤ 3*x*z := hyz.le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rw [Nat.sub_sub_self e1, min_eq_right hxy.le, max_eq_left hxy.le]
  · rw [Nat.sub_sub_self e2, min_eq_left hxy.le, max_eq_right hxy.le]

theorem has_parent {k a b c : ℕ} (h : (a,b,c) ∈ tripleRow (k+1)) :
    (min a (3*a*b-c), max a (3*a*b-c), b) ∈ tripleRow k := by
  rw [tripleRow] at h
  obtain ⟨⟨x,y,z⟩, ht, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨hx,hxy,hyz,_⟩ := in_tree ht
  rwa [recover hx hxy hyz hm]

theorem row_unique {k l x y z : ℕ}
    (hk : (x,y,z) ∈ tripleRow k) (hl : (x,y,z) ∈ tripleRow l) : k = l := by
  induction k generalizing l x y z with
  | zero =>
    cases l with
    | zero => rfl
    | succ l =>
      simp only [tripleRow, List.mem_singleton, Prod.mk.injEq] at hk
      obtain ⟨rfl,rfl,rfl⟩ := hk
      obtain ⟨ha,hb,hc,_⟩ := in_tree (has_parent hl)
      omega
  | succ k ih =>
    cases l with
    | zero =>
      simp only [tripleRow, List.mem_singleton, Prod.mk.injEq] at hl
      obtain ⟨rfl,rfl,rfl⟩ := hl
      obtain ⟨ha,hb,hc,_⟩ := in_tree (has_parent hk)
      omega
    | succ l => exact congrArg Nat.succ (ih (has_parent hk) (has_parent hl))

theorem unique_children {k : ℕ} {p q : ℕ × ℕ × ℕ} (hp : p ∈ tripleRow k)
    (hq : q ∈ tripleRow k) (hne : p ≠ q) :
    List.Disjoint [(p.2.1,p.2.2,3*p.2.1*p.2.2-p.1), (p.1,p.2.2,3*p.1*p.2.2-p.2.1)]
      [(q.2.1,q.2.2,3*q.2.1*q.2.2-q.1), (q.1,q.2.2,3*q.1*q.2.2-q.2.1)] := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := in_tree hp
  obtain ⟨g₁,g₂,g₃,_⟩ := in_tree hq
  rintro ⟨u,v,w⟩ he he'
  exact hne ((recover h₁ h₂ h₃ he).symm.trans (recover g₁ g₂ g₃ he'))

theorem row_nodup (k : ℕ) : (tripleRow k).Nodup := by
  induction k with
  | zero => simp [tripleRow]
  | succ k ih =>
    rw [tripleRow, List.nodup_flatMap]
    constructor
    · rintro ⟨x,y,z⟩ h
      have hxy := (in_tree h).2.1
      simp [hxy.ne']
    · apply List.pairwise_iff_get.mpr
      intro i j h
      exact unique_children (List.get_mem _ i) (List.get_mem _ j) (fun e =>
        h.ne (ih.get_inj_iff.mp e))

theorem tree_injective :
    Function.Injective
      (fun p : Σ k : ℕ, Fin (tripleRow k).length => (tripleRow p.1).get p.2) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ e
  change (tripleRow k).get i = (tripleRow l).get j at e
  have h : (tripleRow k).get i ∈ tripleRow l := e.symm ▸ List.get_mem (tripleRow l) j
  have r : k = l := row_unique (List.get_mem _ i) h
  subst l
  exact congrArg (fun t : Fin (tripleRow k).length => Sigma.mk (β := fun n => Fin (tripleRow n).length) k t)
    ((row_nodup k).get_inj_iff.mp e)

theorem maxima_mem {k z : ℕ} :
    z ∈ maximaRow (k+2) ↔ ∃ x y, (x,y,z) ∈ tripleRow k := by
  rw [maximaRow, List.mem_map]
  constructor
  · rintro ⟨⟨x,y,v⟩, ht, rfl⟩
    exact ⟨x, y, ht⟩
  · rintro ⟨x,y,ht⟩
    exact ⟨(x,y,z),ht,rfl⟩

theorem large {k z : ℕ} (h : z ∈ maximaRow (k+2)) : 2 < z := by
  obtain ⟨x,y,ht⟩ := maxima_mem.mp h
  obtain ⟨hx,hxy,hyz,_⟩ := in_tree ht
  omega

theorem maxima_nodup
    (uniq : ∀ {k l a b c d z : ℕ},
      (a,b,z) ∈ tripleRow k → (c,d,z) ∈ tripleRow l → a = c ∧ b = d)
    (k : ℕ) : (maximaRow k).Nodup := by
  match k with
  | 0 => simp [maximaRow]
  | 1 => simp [maximaRow]
  | k+2 =>
    rw [maximaRow, List.Nodup, List.pairwise_map, List.pairwise_iff_get]
    intro i j hij e
    apply hij.ne
    apply (row_nodup k).get_inj_iff.mp
    have hi := List.get_mem (tripleRow k) i
    have hj := List.get_mem (tripleRow k) j
    generalize (tripleRow k).get i = u at *
    generalize (tripleRow k).get j = v at *
    obtain ⟨a,b,z⟩ := u
    obtain ⟨c,d,w⟩ := v
    change z = w at e
    subst w
    obtain ⟨rfl,rfl⟩ := uniq hi hj
    rfl

theorem maxima_level
    (uniq : ∀ {k l a b c d z : ℕ},
      (a,b,z) ∈ tripleRow k → (c,d,z) ∈ tripleRow l → a = c ∧ b = d)
    {k l z : ℕ} (hk : z ∈ maximaRow k) (hl : z ∈ maximaRow l) : k = l := by
  match k, l with
  | 0, 0 | 1, 1 => rfl
  | 0, 1 | 1, 0 => simp [maximaRow] at hk hl; omega
  | 0, l+2 | 1, l+2 => have := large hl; simp [maximaRow] at hk; omega
  | k+2, 0 | k+2, 1 => have := large hk; simp [maximaRow] at hl; omega
  | k+2,l+2 =>
    obtain ⟨a,b,ha⟩ := maxima_mem.mp hk
    obtain ⟨c,d,hc⟩ := maxima_mem.mp hl
    obtain ⟨rfl,rfl⟩ := uniq ha hc
    rw [row_unique ha hc]

theorem of_unique_triples
    (uniq : ∀ {k l a b c d z : ℕ},
      (a,b,z) ∈ tripleRow k → (c,d,z) ∈ tripleRow l → a = c ∧ b = d) :
    Function.Injective
      (fun p : Σ n : ℕ, Fin (maximaRow n).length => (maximaRow p.1).get p.2) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ e
  change (maximaRow k).get i = (maximaRow l).get j at e
  have h : (maximaRow k).get i ∈ maximaRow l := e.symm ▸ List.get_mem (maximaRow l) j
  have r := maxima_level uniq (List.get_mem _ i) h
  subst l
  exact congrArg (fun t => Sigma.mk (β := fun n => Fin (maximaRow n).length) k t)
    ((maxima_nodup uniq k).get_inj_iff.mp e)

theorem project_index {k a b m : ℕ} (h : (a,b,m) ∈ tripleRow k) :
    ∃ i : Fin (maximaRow (k+2)).length,
      (maximaRow (k+2)).get i = m ∧
      (tripleRow k)[i.val]'(by simpa only [maximaRow,List.length_map] using i.isLt) =
      (a,b,m) := by
  obtain ⟨i,hi⟩ := List.get_of_mem h
  refine ⟨⟨i.val, by simpa only [maximaRow,List.length_map] using i.isLt⟩,?_,hi⟩
  simp only [List.get_eq_getElem] at hi
  simp only [maximaRow, List.get_eq_getElem, List.getElem_map, hi]

theorem triples_of_injective
    (inj : Function.Injective
      (fun p : Σ n : ℕ, Fin (maximaRow n).length => (maximaRow p.1).get p.2))
    {k l a b c d m : ℕ}
    (hp : (a,b,m) ∈ tripleRow k) (hq : (c,d,m) ∈ tripleRow l) : a = c ∧ b = d := by
  obtain ⟨i,hi,hi'⟩ := project_index hp
  obtain ⟨j,hj,hj'⟩ := project_index hq
  have eq := inj (a₁ := ⟨k+2,i⟩) (a₂ := ⟨l+2,j⟩) (hi.trans hj.symm)
  have hk : k = l := Nat.add_right_cancel (congrArg Sigma.fst eq)
  subst l
  have hij : i = j := eq_of_heq (Sigma.mk.inj eq).2
  subst j
  simpa only [Prod.mk.injEq, and_true] using hi'.symm.trans hj'

/-- A repeated small entry forces the unique positive Markoff solution
with two equal entries and strictly larger last entry. -/
theorem diagonal {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (eq : x^2 + x^2 + y^2 = 3*x*x*y) : x = 1 ∧ y = 2 := by
  have hd : x^2 ∣ y^2 := by
    have h₁ : x^2 ∣ 3*x*x*y := ⟨3*y, by ring⟩
    rw [← eq] at h₁
    exact (Nat.dvd_add_right (dvd_add (dvd_refl _) (dvd_refl _))).mp h₁
  obtain ⟨q,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  have hq : 1 < q := by nlinarith
  have eq' : 2 + q^2 = 3*x*q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < x^2 by positivity)
    nlinarith only [eq]
  have hq2 : q ∣ 2 := (Nat.dvd_add_left (dvd_pow_self q (by decide : 2 ≠ 0))).mp
    (eq' ▸ dvd_mul_left q (3*x))
  have := Nat.le_of_dvd (by decide : 0 < 2) hq2
  have : q = 2 := by omega
  subst q
  constructor <;> nlinarith only [eq']

/-- The mutation at the largest entry decreases the height, even
without assuming that this solution came from the tree. -/
theorem descend {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (eq : x^2 + y^2 + z^2 = 3*x*y*z) :
    ∃ r, 0 < r ∧ r < y ∧ r+z = 3*x*y ∧ x^2+y^2+r^2 = 3*x*y*r := by
  have hz : 0 < z := by omega
  have h : z < 3*x*y := by
    apply (mul_lt_mul_iff_left₀ hz).mp
    nlinarith [show 0 < x^2 by positivity]
  let r := 3*x*y-z
  have hr : r+z = 3*x*y := Nat.sub_add_cancel h.le
  have hrz : r*z = x^2+y^2 := by
    nlinarith only [eq, congrArg (fun n : ℕ => n*z) hr]
  have hit : 2*y^2+x^2 < 3*x*y^2 := by
    have hp := Nat.le_mul_of_pos_left (y^2) hx
    nlinarith
  have hlt : r < y := by
    by_contra! g
    nlinarith only [hrz, hit, congrArg (fun n : ℕ => n*y) hr,
      mul_add_mul_le_mul_add_mul g hyz.le]
  refine ⟨r, Nat.sub_pos_of_lt h, hlt, hr, ?_⟩
  nlinarith only [hrz, congrArg (fun n : ℕ => n*r) hr]

/-- Descent to (1,2,5), with both possible orders of the lost coordinate. -/
theorem complete_tree {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (eq : x^2 + y^2 + z^2 = 3*x*y*z) : ∃ k, (x,y,z) ∈ tripleRow k := by
  induction z using Nat.strong_induction_on generalizing x y with
  | h z ih =>
    obtain ⟨r,hr,hry,hs,he⟩ := descend hx hxy hyz eq
    have hm : 3*x*y-r = z := by omega
    rcases lt_trichotomy r x with h | h | h
    · obtain ⟨k,hk⟩ := ih y hyz hr h hxy (by nlinarith)
      refine ⟨k+1, ?_⟩
      rw [tripleRow]
      exact List.mem_flatMap.mpr ⟨(r,x,y), hk, by simp [hm]⟩
    · subst r
      obtain ⟨rfl,rfl⟩ := diagonal hx hxy (by nlinarith)
      have : z = 5 := by omega
      subst z
      exact ⟨0, by simp [tripleRow]⟩
    · obtain ⟨k,hk⟩ := ih y hyz hx h hry (by nlinarith)
      refine ⟨k+1, ?_⟩
      rw [tripleRow]
      exact List.mem_flatMap.mpr ⟨(x,r,y), hk, by simp [hm]⟩

/-- On the open square below m the Markoff polynomial decreases
strictly along comparable integral pairs. -/
theorem interlace {a b c d m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (ham : a < m) (hbm : b < m)
    (hcm : c < m) (hdm : d < m)
    (e₁ : a^2+b^2+m^2 = 3*a*b*m) (e₂ : c^2+d^2+m^2 = 3*c*d*m)
    (hac : a < c) : d < b := by
  by_contra! h
  have hu : 0 < 3*d*m-(a+c) := by nlinarith
  have hv : 0 < 3*a*m-(b+d) := by nlinarith
  nlinarith only [e₁,e₂, mul_pos (sub_pos.mpr hac) hu, mul_nonneg (sub_nonneg.mpr h) hv.le]

/-- Eliminate the two cubic terms by cross-multiplying. -/
theorem product_difference {a b c d m : ℤ}
    (e₁ : a^2+b^2+m^2 = 3*a*b*m) (e₂ : c^2+d^2+m^2 = 3*c*d*m) :
    m^2*(a*b-c*d) = (b*c-a*d)*(b*d-a*c) := by
  linear_combination a*b*e₂ - c*d*e₁

theorem product_sign {a b c d m : ℤ} (ha : 0 < a) (hac : a < c)
    (hcd : c < d) (hdb : d < b)
    (e₁ : a^2+b^2+m^2 = 3*a*b*m) (e₂ : c^2+d^2+m^2 = 3*c*d*m) :
    c*d < a*b := by
  have hc := ha.trans hac
  have hd := hc.trans hcd
  have hu : 0 < b*c-a*d := by nlinarith
  have hv : 0 < b*d-a*c := by nlinarith
  have hp := product_difference e₁ e₂
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m)
    (sub_nonpos.mpr h))) (hp.symm ▸ mul_pos hu hv)

theorem resultant {a b c d m : ℤ}
    (e₁ : a^2+b^2+m^2 = 3*a*b*m) (e₂ : c^2+d^2+m^2 = 3*c*d*m) :
    (a^2+b^2-c^2-d^2)^2 = 9*(a*b-c*d)*(b*c-a*d)*(b*d-a*c) := by
  have he : a^2+b^2-c^2-d^2 = 3*m*(a*b-c*d) := by linear_combination e₁ - e₂
  rw [he]
  linear_combination 9*(a*b-c*d)*(product_difference e₁ e₂)

theorem gap {a b c d m : ℤ} (ha : 0 < a) (hac : a < c)
    (hcd : c < d) (hdb : d < b) (ht : c*d < a*b)
    (hlo : 2*a*b < m) (hhi : m < 3*c*d)
    (e₁ : a^2+b^2+m^2 = 3*a*b*m) (e₂ : c^2+d^2+m^2 = 3*c*d*m) :
    6*a*b*(a*b-c*d) < a^2+b^2-c^2-d^2 ∧
    a^2+b^2-c^2-d^2 < 9*c*d*(a*b-c*d) ∧
    3*a*(a*b-c*d) < b-d := by
  have hf : 6*a*b*(a*b-c*d) < a^2+b^2-c^2-d^2 := by
    nlinarith only [e₁, e₂, mul_lt_mul_of_pos_right hlo (sub_pos.mpr ht)]
  refine ⟨hf, ?_, ?_⟩
  · nlinarith only [e₁, e₂, mul_lt_mul_of_pos_right hhi (sub_pos.mpr ht)]
  · apply (mul_lt_mul_iff_right₀ (by omega : 0 < 2*b)).mp
    nlinarith only [hf, sq_nonneg (b-d), mul_self_lt_mul_self ha.le hac]

/-- A quadratic rational-root test over the integers. First complete the
square to clear half the denominator, then rule out the half-integer. -/
theorem integral_quadratic {f t u v : ℤ} (ht : 0 < t)
    (h : f^2 + v*t^2 = u*t*f) : ∃ m : ℤ, f = t*m ∧ m^2+v = u*m := by
  have disc : (2*f-u*t)^2 = t^2*(u^2-4*v) := by linear_combination 4*h
  have hd := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show t^2 ∣ (2*f-u*t)^2 from ⟨_, disc⟩)
  obtain ⟨n,hn⟩ := show t ∣ 2*f from (dvd_sub_left (dvd_mul_left t u)).mp hd
  have e : n^2 + 4*v = 2*u*n := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
    linear_combination 4*h - (2*f+t*n-2*u*t)*hn
  have hd2 : (2:ℤ) ∣ n^2 := ⟨u*n-2*v, by nlinarith only [e]⟩
  -- A square divisible by 2 has even base.
  obtain ⟨m,hm⟩ := Int.prime_two.dvd_of_dvd_pow hd2
  subst n
  refine ⟨m, ?_, ?_⟩ <;> nlinarith only [e, hn]

/-- No extra integer points appear upon eliminating the common maximum.
Only the ordering, product sign, upper root choice and resultant are used. -/
theorem rebuild {a b c d : ℤ}
    (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b) (ht : c*d < a*b)
    (hf : 6*a*b*(a*b-c*d) < a^2+b^2-c^2-d^2)
    (he : (a^2+b^2-c^2-d^2)^2 = 9*(a*b-c*d)*(b*c-a*d)*(b*d-a*c)) :
    ∃ m : ℤ, b < m ∧ a^2+b^2+m^2 = 3*a*b*m ∧ c^2+d^2+m^2 = 3*c*d*m := by
  have hp : 0 < 3*(a*b-c*d) := by omega
  have eq : (a^2+b^2-c^2-d^2)^2 + (a^2+b^2)*(3*(a*b-c*d))^2 =
      3*a*b*(3*(a*b-c*d))*(a^2+b^2-c^2-d^2) := by
    linear_combination he
  obtain ⟨m,hm,hm'⟩ := integral_quadratic hp eq
  have h2 : 2*a*b < m := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    nlinarith only [hf, hm]
  refine ⟨m,?_,?_,?_⟩
  · nlinarith [show 0 < b by omega]
  · nlinarith only [hm']
  · nlinarith only [hm, hm']

theorem integer_tree {a b m : ℤ} (ha : 0 < a) (hab : a < b) (hbm : b < m)
    (e : a^2+b^2+m^2 = 3*a*b*m) :
    ∃ k, (a.toNat,b.toNat,m.toNat) ∈ tripleRow k := by
  apply complete_tree (by omega) (by omega) (by omega)
  zify
  rwa [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (by omega : 0 ≤ b),
    Int.toNat_of_nonneg (by omega : 0 ≤ m)]

theorem sharp_roots {a b m : ℤ} (ha : 0 < a) (hab : a < b) (hbm : b < m)
    (e : a^2+b^2+m^2 = 3*a*b*m) : 2*a*b < m ∧ m < 3*a*b := by
  obtain ⟨k, hk⟩ := integer_tree ha hab hbm e
  have h := (in_tree hk).2.2.2.2
  zify at h
  rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (by omega : 0 ≤ b),
    Int.toNat_of_nonneg (by omega : 0 ≤ m)] at h
  refine ⟨h, ?_⟩
  apply (mul_lt_mul_iff_left₀ (by omega : 0 < m)).mp
  nlinarith [show 0 < a^2 by positivity]

theorem equal_minimum {a b d m : ℤ}
    (ha : 0 < a) (hab : a < b) (hbm : b < m) (hdm : d < m)
    (e₁ : a^2+b^2+m^2 = 3*a*b*m) (e₂ : a^2+d^2+m^2 = 3*a*d*m) :
    b = d := by
  have h : (b-d)*(3*a*m-(b+d)) = 0 := by linear_combination e₂ - e₁
  have ht : 0 < 3*a*m-(b+d) := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ht.ne')

theorem pairs_unique
    (h : ∀ a b c d m : ℤ, 0 < a → a < c → c < d → d < b → b < m →
      a^2+b^2+m^2 = 3*a*b*m → c^2+d^2+m^2 = 3*c*d*m → False)
    {a b c d m : ℤ} (ha : 0 < a) (hab : a < b) (hbm : b < m) (hc : 0 < c)
    (hcd : c < d) (hdm : d < m)
    (e₁ : a^2+b^2+m^2 = 3*a*b*m) (e₂ : c^2+d^2+m^2 = 3*c*d*m) :
    a = c ∧ b = d := by
  rcases lt_trichotomy a c with hac | hac | hac
  · have hdb := interlace ha (by omega) (by omega) hbm (by omega) hdm e₁ e₂ hac
    exact (h a b c d m ha hac hcd hdb hbm e₁ e₂).elim
  · subst c
    exact ⟨rfl,equal_minimum ha hab hbm hdm e₁ e₂⟩
  · have hbd := interlace hc (by omega) (by omega) hdm (by omega) hbm e₂ e₁ hac
    exact (h c d a b m hc hac hab hbd hdm e₂ e₁).elim

/-- The entire list-indexed question is equivalent to ruling out
strictly interlaced solutions over ℤ. -/
theorem tree_iff_ordered :
    Function.Injective
      (fun p : Σ n : ℕ, Fin (maximaRow n).length => (maximaRow p.1).get p.2) ↔
    ∀ a b c d m : ℤ, 0 < a → a < c → c < d → d < b → b < m →
      a^2+b^2+m^2 = 3*a*b*m → c^2+d^2+m^2 = 3*c*d*m → False := by
  constructor
  · intro fi a b c d m ha hac hcd hdb hbm e₁ e₂
    obtain ⟨k,hk⟩ := integer_tree ha (by omega) hbm e₁
    obtain ⟨l,hl⟩ := integer_tree (by omega) hcd (by omega) e₂
    have := (triples_of_injective fi hk hl).1
    omega
  · intro h
    apply of_unique_triples
    intro k l a b c d m hk hl
    obtain ⟨ha,hab,hbm,e₁,_⟩ := in_tree hk
    obtain ⟨hc,hcd,hdm,e₂,_⟩ := in_tree hl
    zify at ha hab hbm e₁ hc hcd hdm e₂ ⊢
    exact pairs_unique h ha hab hbm hc hcd hdm e₁ e₂

/-- Lower height step. The choice here weakens the claimed lower endpoint
in Fang, Li, Liao, Lu and Tang, Theorem 1.1. -/
def H1 : Prop :=
  ∀ a b c d m : ℤ, 0 < a → a < c → c < d → d < b → b < m →
    a^2+b^2+m^2 = 3*a*b*m → c^2+d^2+m^2 = 3*c*d*m →
    (2 : ℤ)^(2^428 : ℕ) < m

/-- The independent upper height step from the same theorem. -/
def H2 : Prop :=
  ∀ a b c d m : ℤ, 0 < a → a < c → c < d → d < b → b < m →
    a^2+b^2+m^2 = 3*a*b*m → c^2+d^2+m^2 = 3*c*d*m →
    m < (2 : ℤ)^(2^8987 : ℕ)

/-- A finite four-coordinate exclusion. The last equality to rule out
is the resultant with the shared maximum eliminated. The gap and the
two inequalities for the difference of square sums select the relevant
part of this surface. The product cutoffs bound all four coordinates. -/
def H3 : Prop :=
  ∀ a b c d : ℤ, 0 < a → a < c → c < d → d < b → c*d < a*b →
    (2 : ℤ)^(2^428 : ℕ) < 3*c*d → 2*a*b < (2 : ℤ)^(2^8987 : ℕ) →
    3*a*(a*b-c*d) < b-d →
    6*a*b*(a*b-c*d) < a^2+b^2-c^2-d^2 →
    a^2+b^2-c^2-d^2 < 9*c*d*(a*b-c*d) →
    (a^2+b^2-c^2-d^2)^2 ≠ 9*(a*b-c*d)*(b*c-a*d)*(b*d-a*c)

/-- Both directions are useful. In particular, a counterexample to the
finite exclusion would give actual indices at which the maximum repeats. -/
theorem reduction_iff :
    Function.Injective
      (fun p : Σ n : ℕ, Fin (maximaRow n).length => (maximaRow p.1).get p.2) ↔
    H1 ∧ H2 ∧ H3 := by
  rw [tree_iff_ordered]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d m ha hac hcd hdb hbm e₁ e₂
      exact (h a b c d m ha hac hcd hdb hbm e₁ e₂).elim
    · intro a b c d m ha hac hcd hdb hbm e₁ e₂
      exact (h a b c d m ha hac hcd hdb hbm e₁ e₂).elim
    · intro a b c d ha hac hcd hdb ht _ _ _ hf _ he
      obtain ⟨m,hbm,e₁,e₂⟩ := rebuild ha hac hcd hdb ht hf he
      exact h a b c d m ha hac hcd hdb hbm e₁ e₂
  · rintro ⟨low,high,surface⟩ a b c d m ha hac hcd hdb hbm e₁ e₂
    have ht := product_sign ha hac hcd hdb e₁ e₂
    have hlo := (sharp_roots ha (hac.trans (hcd.trans hdb)) hbm e₁).1
    have hhi := (sharp_roots (ha.trans hac) hcd (hdb.trans hbm) e₂).2
    obtain ⟨hf,hf',hg⟩ := gap ha hac hcd hdb ht hlo hhi e₁ e₂
    have lo := low a b c d m ha hac hcd hdb hbm e₁ e₂
    have hi := high a b c d m ha hac hcd hdb hbm e₁ e₂
    exact surface a b c d ha hac hcd hdb ht (lo.trans hhi) (hlo.trans hi)
      hg hf hf' (resultant e₁ e₂)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a327345.main := by
  intro lo hi finite
  exact reduction_iff.mpr ⟨lo,hi,finite⟩

end OMA.R_oeis_a327345_R2
