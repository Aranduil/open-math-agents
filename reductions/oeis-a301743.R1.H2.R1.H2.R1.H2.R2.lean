import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A301743. A sparse residue class at arbitrarily late cutoffs

Credit: @Magicalliuning (Liuning Peng), assisted by OpenAI Codex (GPT-6).
Question by Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
Parent reduction #400065. The earlier split #403980 uses both terminal
classes at all sufficiently large widths. Here a single selected class
at each of a subsequence of widths suffices under eventual growth.
We count least suffix representatives as in the A303462 work by
Liuning Peng (erase303, commit ebe6423) and use guarded truncation
as in #385781 by @bjquinn. Both hypotheses are open.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open OMA.S_oeis_a301743
open scoped Classical

theorem trunc {P : ℕ → Prop} (closed : ∀ x, P x → P (x/10))
    {x : ℕ} (hx : P x) (k : ℕ) : P (x/10^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have h := closed _ ih
    rwa [Nat.div_div_eq_div_mul, ←pow_succ] at h

/-- A missing prefix eliminates one quotient from every residue.
A residue without a short representative pays for a distinct minimum. -/
theorem quotient_cost (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (n k p : ℕ) (hp : p < 10^k) (miss : ¬ P p) :
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    let S := fun j : ℕ => (A j).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
      ∀ y < x, y%10^d = x%10^d → ¬ P y
    (A (n+k)).card ≤ (10^k-1)*((A n).card + (S (n+k)).card) := by
  intro A S
  let Q := (Finset.range (10^k)).erase p
  let U := A n ∪ S (n+k)
  let f := fun z : ℕ × ℕ => z.2%10^n + 10^n*z.1
  have sub : A (n+k) ⊆ (Q ×ˢ U).image f := by
    intro x hx
    obtain ⟨lt,h⟩ := Finset.mem_filter.mp hx
    have small := Finset.mem_range.mp lt
    have hq : x/10^n ∈ Q := by
      have neq : x/10^n ≠ p := fun e => miss (e ▸ trunc closed h n)
      exact Finset.mem_erase.mpr ⟨neq,Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [←pow_add,Nat.add_comm k n];exact small))⟩
    have ex : ∃ y, P y ∧ y%10^n = x%10^n := ⟨x,h,rfl⟩
    let z := Nat.find ex
    have hz : P z ∧ z%10^n = x%10^n := Nat.find_spec ex
    have le : z ≤ x := Nat.find_min' ex ⟨h,rfl⟩
    have mem : z ∈ U := by
      rcases lt_or_ge z (10^n) with l|l
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,hz.1⟩)
      have pos : 0 < z := lt_of_lt_of_le (by positivity) l
      let d := Nat.log 10 z
      have hl : 10^d ≤ z ∧ z < 10^(d+1) :=
        (Nat.log_eq_iff (.inr ⟨by decide,pos.ne'⟩)).mp rfl
      have nd : n ≤ d := by
        by_contra! hlt
        exact hl.2.not_ge ((Nat.pow_le_pow_right (by decide : 0<10) hlt).trans l)
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (le.trans_lt small),hz.1⟩,d,hl.1,hl.2,?_⟩
      intro y hy eq hyP
      have dv := Nat.pow_dvd_pow 10 nd
      exact Nat.find_min ex hy ⟨hyP,by rw [←Nat.mod_mod_of_dvd y dv,eq,
        Nat.mod_mod_of_dvd z dv,hz.2]⟩
    exact Finset.mem_image.mpr ⟨(x/10^n,z),Finset.mem_product.mpr ⟨hq,mem⟩,
      (show z%10^n+10^n*(x/10^n)=x by rw [hz.2,Nat.mod_add_div])⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, show Q.card=10^k-1 by
    unfold Q;rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp),Finset.card_range]]
  exact Nat.mul_le_mul_left _ (Finset.card_union_le _ _)

/-- Every present descendant of a minimal suffix representative remains
minimal. Leading zeroes of the appended block are included. -/
theorem inherited {P : ℕ → Prop} (closed : ∀ x, P x → P (x/10))
    {u d : ℕ} (lo : 10^d ≤ u) (hi : u < 10^(d+1))
    (none : ∀ y < u, y%10^d = u%10^d → ¬ P y)
    {t z : ℕ} (hz : z < 10^t) :
    let x := 10^t*u+z
    10^(d+t) ≤ x ∧ x < 10^(d+t+1) ∧
      ∀ y < x, y%10^(d+t) = x%10^(d+t) → ¬ P y := by
  dsimp only
  have pow : 0 < 10^t := by positivity
  have xmod : (10^t*u+z)%10^t=z := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
  have xdiv : (10^t*u+z)/10^t=u := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ pow,Nat.div_eq_of_lt hz,Nat.zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [Nat.add_comm d t,pow_add]
    exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_right _ _)
  · rw [show d+t+1=t+(d+1) by omega,pow_add]
    have e := Nat.mul_le_mul_left (10^t) (show u+1 ≤ 10^(d+1) from hi)
    rw [Nat.mul_succ] at e;omega
  intro y hy he hq
  have hy' : y%10^t = z := by
    have dvd := Nat.pow_dvd_pow 10 (show t ≤ d+t by omega)
    rw [←Nat.mod_mod_of_dvd y dvd,he,Nat.mod_mod_of_dvd _ dvd,xmod]
  have small : y/10^t < u := by
    by_contra! h
    have hx := Nat.mul_le_mul_left (10^t) h
    have q := Nat.mod_add_div y (10^t)
    rw [hy'] at q
    omega
  have same : (y/10^t)%10^d = u%10^d := by
    have hv := congrArg (fun x : ℕ => x/10^t) he
    change y%10^(d+t)/10^t = (10^t*u+z)%10^(d+t)/10^t at hv
    rwa [pow_add,Nat.mod_mul_left_div_self,Nat.mod_mul_left_div_self,xdiv] at hv
  exact none _ small same (trunc closed hq t)

theorem reach_mod (x q r : ℕ) (hr : r < q) : ∃ z < q, (x+z)%q = r := by
  have h := Nat.mod_lt x (by omega : 0 < q)
  rcases le_or_gt (x%q) r with hle|hgt
  · refine ⟨r-x%q,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : r-x%q < q),
      Nat.add_sub_of_le hle,Nat.mod_eq_of_lt hr]
  · refine ⟨q+r-x%q,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : q+r-x%q < q),
      Nat.add_sub_of_le (by omega : x%q ≤ q+r),Nat.add_mod_left,Nat.mod_eq_of_lt hr]

/-- Every complete short block has a child in the selected class.
Each missing child costs one unit of the branching deficit. -/
theorem class_cost (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (n t q r : ℕ) (hq : q ≤ 10^t) (hr : r < q) :
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    let S := fun j : ℕ => (A j).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
      ∀ y < x, y%10^d = x%10^d → ¬ P y
    (A (n+t)).card + (S n).card ≤ 10^t*(A n).card +
      ((S (n+t)).filter fun x => x%q = r).card := by
  intro A S
  let V := (S (n+t)).filter fun x => x%q = r
  let U := Finset.range (10^t) ×ˢ A n
  let W := U.filter fun z => P (10^t*z.2+z.1)
  have pow : 0 < 10^t := by positivity
  have covers : A (n+t) ⊆ W.image (fun z => 10^t*z.2+z.1) := by
    intro x hx
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hx
    have h : x / 10^t < 10^n := (Nat.div_lt_iff_lt_mul pow).mpr
      (by rw [←pow_add];exact Finset.mem_range.mp hl)
    have eq : 10^t*(x/10^t)+x%10^t=x := Nat.div_add_mod x _
    refine Finset.mem_image.mpr ⟨(x%10^t,x/10^t), Finset.mem_filter.mpr ⟨?_,?_⟩,eq⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x pow),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,trunc closed hp t⟩⟩
    · change P (10^t*(x/10^t)+x%10^t)
      rwa [eq]
  have chosen : S n ⊆ (U \ W).image Prod.snd ∪ V.image (fun x => x / 10^t) := by
    intro u hu
    obtain ⟨ha,d,hlo,hhi,hmin⟩ := Finset.mem_filter.mp hu
    obtain ⟨z,hz,he⟩ := reach_mod (10^t*u) q r hr
    have small := hz.trans_le hq
    by_cases h : P (10^t*u+z)
    · have lt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have high : 10^t*u+z < 10^(n+t) := by
        rw [Nat.add_comm n t,pow_add]
        have hle := Nat.mul_le_mul_left (10^t) (show u+1 ≤ 10^n from lt)
        rw [Nat.mul_succ] at hle
        omega
      have mem : 10^t*u+z ∈ V := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr high,h⟩,d+t,inherited closed hlo hhi hmin small⟩,he⟩
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨_,mem,by
        rw [Nat.add_comm,Nat.add_mul_div_left _ _ pow,Nat.div_eq_of_lt small,Nat.zero_add]⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(z,u),Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr small,ha⟩,fun h' => h (Finset.mem_filter.mp h').2⟩,rfl⟩)
  have h1 := (Finset.card_le_card covers).trans Finset.card_image_le
  have h2 := (Finset.card_le_card chosen).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have cost := Finset.card_sdiff_add_card_eq_card (show W ⊆ U from Finset.filter_subset _ _)
  have eq : U.card = 10^t*(A n).card := by unfold U;rw [Finset.card_product,Finset.card_range]
  change _ ≤ _ + V.card
  omega

theorem capacity (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) (n t : ℕ) :
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    (A (n+t)).card ≤ 10^t*(A n).card := by
  intro A
  let U := Finset.range (10^t) ×ˢ A n
  have sub : A (n+t) ⊆ U.image (fun z => 10^t*z.2+z.1) := by
    intro x hx
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hx
    have h : x / 10^t < 10^n := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [←pow_add];exact Finset.mem_range.mp hl)
    exact Finset.mem_image.mpr ⟨(x%10^t,x/10^t), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt x (by positivity)),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,trunc closed hp t⟩⟩,Nat.div_add_mod x _⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  unfold U
  rw [Finset.card_product,Finset.card_range]

/-- One nearly saturated window prices all selected terminal classes
at its middle cutoff. A,Y,Z,T count prefixes at four successive cuts.
U counts minima at Y and V those in one class at Z. -/
theorem price (A Y Z T U V B E : ℕ) (hb : 0 < B) (he : 0 < E)
    (coarse : Y ≤ B*A) (mid : Z ≤ E*Y) (fine : T ≤ B*Z)
    (hole : Y ≤ (B-1)*(A+U)) (transfer : Z+U ≤ E*Y+V)
    (growth : 2*(B*(E*(B*A))) < 2*T+A) :
    Z < 2*B*B*E*V := by
  let delta := E*(B*A)-Z
  have m := Nat.mul_le_mul_left E coarse
  have diff : delta+Z=E*(B*A) := Nat.sub_add_cancel (mid.trans m)
  have c : B*A-Y ≤ delta := by
    have eq := Nat.mul_sub E (B*A) Y
    have ge := Nat.le_mul_of_pos_left (B*A-Y) he
    omega
  have hU : U ≤ delta+V := by omega
  have hB : (B-1)*(A+U)+(A+U)=B*(A+U) := by
    rw [←Nat.succ_mul,show (B-1).succ=B by omega]
  rw [Nat.mul_add B A U] at hB
  have hD : B*delta + B*Z = B*(E*(B*A)) := by rw [←Nat.mul_add,diff]
  have scaled := Nat.mul_le_mul_left (B-1) hU
  have expand (x : ℕ) : (B-1)*x+x=B*x := by
    rw [←Nat.succ_mul,show (B-1).succ=B by omega]
  rw [Nat.mul_add] at scaled
  have eu := expand U
  have ed := expand delta
  have ev := expand V
  have high : A < 2*(B*V) := by omega
  have bound := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left high hb) he
  have eq : E*(B*(2*(B*V))) = 2*B*B*E*V := by ring
  exact (mid.trans m).trans_lt (bound.trans_eq eq)

theorem priced_window (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (n k t p q r : ℕ) (hp : p < 10^k) (miss : ¬ P p)
    (hq : q ≤ 10^t) (hr : r < q) :
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    let S := fun j : ℕ => (A j).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
      ∀ y < x, y%10^d = x%10^d → ¬ P y
    2*(10^(k+t+k)*(A n).card) < 2*(A (n+(k+t+k))).card+(A n).card →
    (A (n+k+t)).card < 2*10^k*10^k*10^t*((S (n+k+t)).filter fun x => x%q=r).card := by
  intro A S growth
  apply price (A n).card (A (n+k)).card _ (A (n+k+t+k)).card (S (n+k)).card _
    (10^k) (10^t) (by positivity) (by positivity) (capacity P closed n k)
    (capacity P closed (n+k) t) (capacity P closed (n+k+t) k)
    (quotient_cost P closed n k p hp miss) (class_cost P closed (n+k) t q r hq hr)
  rw [←Nat.add_assoc n (k+t) k,←Nat.add_assoc n k t,
    show 10^(k+t+k)*(A n).card = 10^k*(10^t*(10^k*(A n).card)) by
      rw [pow_add 10 (k+t),pow_add 10 k t];ring] at growth
  exact growth

theorem pref_closed (a : ℕ → ℕ) (x : ℕ)
    (h : ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse) :
    ∃ i ≥ 12, (Nat.digits 10 (x/10)).reverse <+: (Nat.digits 10 (a i)).reverse := by
  by_cases hz : x = 0
  · simpa [hz] using h
  obtain ⟨i,hi,hp⟩ := h
  have hd : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
    have he := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
    rwa [Nat.mod_add_div] at he
  rw [hd,List.reverse_cons] at hp
  exact ⟨i,hi,(List.prefix_append _ _).trans hp⟩

/-- Round the modulus up to one power of ten. -/
theorem decimal_scale {q : ℕ} (hq : 0 < q) : ∃ t : ℕ, q ≤ 10^t ∧ 10^t ≤ 10*q := by
  have ex : ∃ t : ℕ, q ≤ 10^t := ⟨q,(Nat.lt_pow_self (by decide : 1 < 10)).le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases h : Nat.find ex with
  | zero => rw [pow_zero];omega
  | succ t =>
    have prev : 10^t < q := lt_of_not_ge (Nat.find_min ex (show t < Nat.find ex by omega))
    rw [pow_succ']
    exact Nat.mul_le_mul_left 10 prev.le

/-- A single missing p fixes the constant before the modulus is chosen.
For each q all classes are expensive at every sufficiently late cutoff. -/
theorem uniform_obstruction (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (k p : ℕ) (hk : 0 < k) (hp : p < 10^k) (miss : ¬ P p) :
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    let S := fun j : ℕ => (A j).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
      ∀ y < x, y%10^d = x%10^d → ¬ P y
    (∀ u : ℕ, 0 < u → ∃ N, ∀ n ≥ N,
      2*(10^u*(A n).card) < 2*(A (n+u)).card+(A n).card) →
    ∀ q : ℕ, 0 < q → ∃ N, ∀ n ≥ N, ∀ r < q,
      (A n).card < 20*10^k*10^k*q*((S n).filter fun x => x%q=r).card := by
  intro A S grow q hq
  obtain ⟨t,low,high⟩ := decimal_scale hq
  obtain ⟨N,hN⟩ := grow (k+t+k) (by omega)
  refine ⟨N+k+t,?_⟩
  intro j hj r hr
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show k+t ≤ j by omega)
  have cost := priced_window P closed n k t p q r hp miss low hr (hN n (by omega))
  have sc : 2*10^k*10^k*10^t ≤ 20*10^k*10^k*q := by
    refine (Nat.mul_le_mul_left (2*10^k*10^k) high).trans_eq ?_
    ring
  rw [show j=n+k+t by omega]
  exact cost.trans_le (Nat.mul_le_mul_right _ sc)

/-- Each fixed width has nearly saturated windows at every sufficiently
large starting point. Positive upper prefix density suffices. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N,
      2*(10^k*(A n).card) < 2*(A (n+k)).card+(A n).card

/-- For any requested saving, choose a positive modulus. At arbitrarily
late cutoffs one class has at most the indicated fraction of the average
dictionary size per class. The residue can depend on the cutoff. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    let S := fun j : ℕ => (A j).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
      ∀ y < x, y%10^d = x%10^d → ¬ P y
    ∀ L : ℕ, ∃ q > 0, ∀ N, ∃ n ≥ N, ∃ r < q,
      L*q*((S n).filter fun x => x%q=r).card ≤ (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R1.H2 := by
  intro grow sparse a ha hv
  let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  have closed : ∀ x, P x → P (x/10) := pref_closed a
  have all (p : ℕ) : P p := by
    by_contra miss
    let k := p+1
    have hp : p < 10^k := lt_trans (Nat.lt_succ_self p) (Nat.lt_pow_self (by decide))
    obtain ⟨q,hq,cheap⟩ := sparse a ha hv (20*10^k*10^k)
    obtain ⟨N,hN⟩ := uniform_obstruction P closed k p (by unfold k;omega) hp miss
      (grow a ha hv) q hq
    obtain ⟨n,hn,r,hr,hcost⟩ := cheap N
    exact (hN n hn r hr).not_ge hcost
  let A := fun j : ℕ => (Finset.range (10^j)).filter P
  let B := fun j => (A j).filter (fun y => ∃ d, y < 10^(d+1) ∧ ¬ P (y%10^d))
  change ∀ L : ℕ, ∃ N, ∀ n ≥ N, L*(B n).card ≤ (A n).card
  intro L
  refine ⟨0,fun n _ => ?_⟩
  have zero : B n = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x h
    obtain ⟨_,d,_,bad⟩ := Finset.mem_filter.mp h
    exact bad (all _)
  rw [zero,Finset.card_empty,Nat.mul_zero]
  exact Nat.zero_le _

end OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
