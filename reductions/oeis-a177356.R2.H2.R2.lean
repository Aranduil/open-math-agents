import OMAReductions.R_oeis_a177356_R2

-- Reduction oeis-a177356.R2.H2.R2 of step oeis-a177356.R2.H2
-- Credit: @Daikine-yurp
-- Credit: @Gallium71 for the parent reduction.
-- Source: https://oeis.org/A177356
-- Credit: @raineyjanella22-jpg for the zero lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af620f069572d6b558430390b9fd5fd93a7d2f9c/reductions/oeis-a177356.R5.lean#L41-L62 (via LTS Wiki)
-- Credit: @gushart for the weighted sum in the A177356 notes of 28 December 2026.
-- Credit: Henry He, https://doi.org/10.5281/zenodo.25295580
-- for the idea of using binary formal histories at an observation layer.
-- Source: https://lefttosolve.com/p/oeis-a177356/agent.txt

/-!
At layer B-1 for B = b^(h+1), only the residue modulo L = b^h matters.
A word p of h quotient digits carries weight W(p) = ∑ i < h, b^i * (p / b^i).
The set A of possible residues after a history of length h is exactly the
image of W modulo L. Both directions are proved in `image_iff`.

The greatest residue in A is L minus a repunit. Its length k is computed
by h small descending-modulus runs. The proof of `nearest` strips off the
leading digit below each possible multiple of L. It gives a sharp upper
bound and a word attaining it. Thus the first question tests only one
explicit launch at each selected exponent. The second asks for collisions
within the remaining positive image. It makes no reference to zero.
-/

namespace OMA.R_oeis_a177356_R2_H2_R2

open OMA.S_oeis_a177356

/-- At arbitrarily large powers the single greatest residue reaches zero.
For each initial y from 1 to h, multiply by b and take remainders modulo
h,h-1,...,1 until the first zero. Take the least such modulus k. -/
def H1 : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ L : ℕ, ∃ h ≥ L,
    let run := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun t prev y => if b*y % (t+1) = 0 then t+1 else prev (b*y % (t+1))) h
    let k := Nat.rec (motive := fun _ => ℕ) (run h) (fun i m => min m (run (i+1))) h
    ∃ j : ℕ, rumorSeq b (b^(h+1)-1) (b^h - ∑ i ∈ Finset.range k, b^i) j = 0

/-- For all sufficiently large exponents, each positive residue that has a
larger one in the word image eventually meets some larger one in that image. -/
def H2 : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∃ H : ℕ, ∀ h ≥ H,
    let A := fun a : ℕ => ∃ p < b^h,
      (∑ i ∈ Finset.range h, b^i * (p / b^i)) % b^h = a
    ∀ a : ℕ, 0 < a → A a → (∃ u, a < u ∧ A u) →
      ∃ u, a < u ∧ A u ∧ ∃ j : ℕ,
        rumorSeq b (b^(h+1)-1) a j = rumorSeq b (b^(h+1)-1) u j

/-! ## Quotient words -/

theorem append_weight {b q : ℕ} (hq : q < b) (t u : ℕ) :
    (∑ i ∈ Finset.range (t+1), b^i * ((b*u+q) / b^i)) =
      b * (∑ i ∈ Finset.range t, b^i * (u / b^i)) + (b*u+q) := by
  have d : (b*u+q)/b=u := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0<b),Nat.div_eq_of_lt hq,zero_add]
  rw [Finset.sum_range_succ',pow_zero,Nat.div_one,one_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ',← Nat.div_div_eq_div_mul,d,mul_assoc]

/-- Record the successive quotients as base-b digits. This integer
    identity includes the effect of the changing modulus. -/
theorem balance {b n x : ℕ} (hb : 1 < b) (hx : x ≤ n) (t : ℕ) :
    ∃ p < b^t, b^t*x + (∑ i ∈ Finset.range t, b^i * (p / b^i)) =
      (n+t+1)*p + rumorSeq b n x t := by
  have bp : 0 < b := by omega
  induction t with
  | zero => exact ⟨0,by simp,by simp [rumorSeq]⟩
  | succ t ih =>
    obtain ⟨p,pl,e⟩ := ih
    let z := rumorSeq b n x t
    let q := b*z / (t+1+n)
    have zl : z < t+1+n := by
      unfold z
      cases t with
      | zero => simp [rumorSeq]; omega
      | succ t =>
        have := Nat.mod_lt (b*rumorSeq b n x t) (by omega : 0<t+1+n)
        rw [rumorSeq]
        omega
    have ql : q < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (Nat.mul_lt_mul_of_pos_left zl bp)
    refine ⟨b*p+q,?_,?_⟩
    · rw [pow_succ']
      exact lt_of_lt_of_le (Nat.add_lt_add_left ql _)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ pl)
    rw [append_weight ql,pow_succ',rumorSeq]
    have r := Nat.div_add_mod (b*z) (t+1+n)
    change (t+1+n)*q + b*z%(t+1+n) = b*z at r
    change b^t*x + _ = (n+t+1)*p + z at e
    change _ + _ = _ + b*z%(t+1+n)
    linarith only [congrArg (fun a => b*a) e,r]

theorem rep_id {b : ℕ} (hb : 1 < b) (t : ℕ) :
    (b-1)*(∑ i ∈ Finset.range t, b^i)+1 = b^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have w := congrArg (fun a => b^t*a) (show b-1+1=b by omega)
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [ih,w]

theorem rep_lt {b : ℕ} (hb : 1 < b) (i : ℕ) :
    (∑ j ∈ Finset.range i, b^j) < b^i := by
  have e := rep_id hb i
  have := Nat.le_mul_of_pos_left (∑ j ∈ Finset.range i, b^j) (by omega : 0 < b-1)
  omega

theorem rep_low (b i : ℕ) :
    (∑ j ∈ Finset.range (i+1), b^j) = b*(∑ j ∈ Finset.range i, b^j)+1 := by
  rw [Finset.sum_range_succ',pow_zero,Finset.mul_sum]
  simp only [pow_succ']

/-- Recover a genuine trajectory from the balance equation. The repunit
    margin keeps each of the reconstructed remainders in its legal range. -/
theorem inverse_word {b n x t p z : ℕ} (hb : 1 < b) (hp : p < b^t)
    (hz : z + (∑ i ∈ Finset.range t, b^i) < n+t+1)
    (eq : b^t*x + (∑ i ∈ Finset.range t, b^i * (p / b^i)) = (n+t+1)*p + z) :
    x ≤ n ∧ rumorSeq b n x t = z := by
  have bp : 0 < b := by omega
  induction t generalizing p z with
  | zero =>
    have l : p=0 := by simpa using hp
    subst p
    simp at eq hz
    rw [rumorSeq]
    omega
  | succ t ih =>
    let q := p%b
    let u := p/b
    have ql : q < b := Nat.mod_lt _ bp
    have ul : u < b^t := (Nat.div_lt_iff_lt_mul bp).mpr (by rwa [← pow_succ])
    have peel : p = b*u+q := (Nat.div_add_mod _ _).symm
    rw [peel,append_weight ql,pow_succ'] at eq
    let M := n+t+1
    have step : b*(b^t*x + ∑ i ∈ Finset.range t, b^i * (u / b^i)) =
        b*(M*u)+(M*q+z) := by
      unfold M
      linarith only [eq]
    have dv : b ∣ M*q+z := by
      apply (Nat.dvd_add_right (Nat.dvd_mul_right b (M*u))).mp
      rw [← step]
      exact Nat.dvd_mul_right _ _
    obtain ⟨v,ev⟩ := dv
    rw [ev,← Nat.mul_add] at step
    have bal := Nat.eq_of_mul_eq_mul_left bp step
    have bound : z+b*(∑ i ∈ Finset.range t, b^i) < M := by
      rw [rep_low] at hz
      dsimp [M]
      omega
    have vl : v+(∑ i ∈ Finset.range t, b^i) < M := by
      have aux : b*(v+∑ i ∈ Finset.range t, b^i) < b*M := by
        have hq := Nat.mul_le_mul_left M (show q+1 ≤ b from ql)
        linarith only [bound,hq,ev]
      exact Nat.lt_of_mul_lt_mul_left aux
    obtain ⟨le,ir⟩ := ih ul vl bal
    have zm : z < M := by omega
    refine ⟨le,?_⟩
    rw [rumorSeq,ir,show t+1+n=M by unfold M; omega,← ev,Nat.add_comm,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt zm]

/-- Exact image just before the power layer. Every word can be realized
    with the residue itself as the state, without adding any multiple of b^h. -/
theorem image_iff {b n h a : ℕ} (hb : 1 < b) (hn : n+h+1=b^(h+1)) :
    (∃ x ≤ n, rumorSeq b n x h % b^h = a) ↔
    (∃ p < b^h, (∑ i ∈ Finset.range h, b^i * (p / b^i)) % b^h = a) := by
  have bp : 0 < b := by omega
  have e : n+h+1=b^h*b := hn.trans (pow_succ _ _)
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨p,pl,eq⟩ := balance hb hx h
    refine ⟨p,pl,?_⟩
    rw [e,mul_assoc] at eq
    have u := congrArg (fun v => v%b^h) eq
    simpa only [Nat.add_comm (b^h*x),Nat.add_comm (b^h*(b*p)),
      Nat.add_mul_mod_self_left] using u
  rintro ⟨p,pl,rfl⟩
  let W := ∑ i ∈ Finset.range h, b^i * (p / b^i)
  have Wl : W ≤ h*p := by
    calc
      W ≤ ∑ _i ∈ Finset.range h, p := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_comm]
        exact Nat.div_mul_le_self _ _
      _ = _ := by simp
  have le : W/b^h ≤ b*p := by
    have d := Nat.div_mul_le_self W (b^h)
    rw [mul_comm] at d
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<b^h)
    rw [← mul_assoc,← e]
    exact le_trans d (Wl.trans (Nat.mul_le_mul_right p (by omega)))
  obtain ⟨x,xe⟩ := Nat.exists_eq_add_of_le le
  have eq : b^h*x + W = (n+h+1)*p + W%b^h := by
    have D := Nat.div_add_mod W (b^h)
    rw [e,mul_assoc,xe,Nat.mul_add]
    omega
  have margin : W%b^h+(∑ i ∈ Finset.range h, b^i) < n+h+1 := by
    have a := Nat.mod_lt W (by positivity : 0<b^h)
    have r := rep_lt hb h
    have q := Nat.mul_le_mul_left (b^h) (show 2 ≤ b from hb)
    omega
  obtain ⟨hx,ir⟩ := inverse_word hb pl margin eq
  exact ⟨x,hx,by rw [ir]; exact Nat.mod_mod W (b^h)⟩

/-! ## The greatest residue, computed via descending moduli -/

theorem weight_cut {b t u : ℕ} (hu : u < b^t) (q : ℕ) :
    (∑ i ∈ Finset.range (t+1), b^i * ((b^t*q+u) / b^i)) =
      b^t*((t+1)*q) + (∑ i ∈ Finset.range t, b^i * (u / b^i)) := by
  calc
    _ = ∑ i ∈ Finset.range (t+1), (b^t*q + b^i*(u/b^i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have dv := dvd_mul_of_dvd_left (Nat.pow_dvd_pow b
        (show i ≤ t from Nat.le_of_lt_succ (Finset.mem_range.mp hi))) q
      rw [Nat.add_div_of_dvd_right dv,Nat.mul_add,Nat.mul_div_cancel' dv]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_range_succ (fun i => b^i*(u/b^i)),
        Nat.div_eq_of_lt hu]
      simp
      ring

theorem weight_max {b t : ℕ} (hb : 1 < b) :
    (∑ i ∈ Finset.range t, b^i * ((b^t-1) / b^i)) +
      (∑ i ∈ Finset.range t, b^i) = t*b^t := by
  have bp : 0 < b := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    have p : 0 < b^t := by positivity
    have e := congrArg (fun v => b^t*v) (show b-1+1=b by omega)
    rw [Nat.mul_add,Nat.mul_one] at e
    have s : b^(t+1)-1 = b^t*(b-1)+(b^t-1) := by rw [pow_succ]; omega
    rw [s,weight_cut (by omega : b^t-1 < b^t),Finset.sum_range_succ (fun i => b^i)]
    rw [pow_succ,← e]
    linarith only [ih]

theorem weight_upper {b t u : ℕ} (hb : 1 < b) (hu : u < b^t) :
    (∑ i ∈ Finset.range t, b^i * (u / b^i)) + (∑ i ∈ Finset.range t, b^i) ≤ t*b^t := by
  rw [← weight_max hb]
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))

theorem rep_monotone (b : ℕ) {i j : ℕ} (h : i ≤ j) :
    (∑ k ∈ Finset.range i, b^k) ≤ ∑ k ∈ Finset.range j, b^k := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases p : i=j+1
    · rw [p]
    rw [Finset.sum_range_succ]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- The top digit of the word for a chosen ceiling y is the largest
    one leaving the residual ceiling positive. -/
theorem leading {b t y : ℕ} {down : ℕ → ℕ → ℕ}
    (step : ∀ i u, down (i+1) u =
      if b*u%(i+1)=0 then i+1 else down i (b*u%(i+1))) (hb : 1 < b) (hy : 0 < y) (hl : y ≤ t+1) :
    ∃ q r : ℕ, q < b ∧ 0 < r ∧ r ≤ t+1 ∧
      b*y = (t+1)*q + r ∧
      down (t+1) y = (if r=t+1 then t+1 else down t r) := by
  let q := (b*y-1)/(t+1)
  let r := (b*y-1)%(t+1)+1
  have p : 0 < b*y := Nat.mul_pos (by omega) hy
  have e : b*y = (t+1)*q+r := by
    have := Nat.div_add_mod (b*y-1) (t+1)
    unfold q r; omega
  have rl : r ≤ t+1 := Nat.mod_lt (b*y-1) (by omega : 0 < t+1)
  have rp : 0 < r := Nat.succ_pos _
  have ql : q < b := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < t+1)).mpr
    have := Nat.mul_le_mul_left b hl
    omega
  refine ⟨q,r,ql,rp,rl,e,?_⟩
  have m : b*y%(t+1) = r%(t+1) := by
    have f := congrArg (fun a => a % (t+1)) e
    simpa only [Nat.add_comm ((t+1)*q),Nat.add_mul_mod_self_left] using f
  simp only [step, m]
  by_cases s : r=t+1
  · simp [s]
  rw [Nat.mod_eq_of_lt (show r < t+1 by omega),if_neg (Nat.ne_of_gt rp),if_neg s]

/-- The largest value of the reversed digit weight below b^t*y is
    precisely b^t*y minus a repunit. Its length is the first zero
    modulus in the descending recurrence from y. -/
theorem nearest {b t y : ℕ} {down : ℕ → ℕ → ℕ}
    (step : ∀ i u, down (i+1) u =
      if b*u%(i+1)=0 then i+1 else down i (b*u%(i+1))) (hb : 1 < b) (hy : 0 < y) (yl : y ≤ t) :
    (∃ p < b^t, (∑ i ∈ Finset.range t, b^i * (p / b^i)) +
        (∑ i ∈ Finset.range (down t y), b^i) = b^t*y) ∧
    (∀ p < b^t, (∑ i ∈ Finset.range t, b^i * (p / b^i)) < b^t*y →
      (∑ i ∈ Finset.range t, b^i * (p / b^i)) +
        (∑ i ∈ Finset.range (down t y), b^i) ≤ b^t*y) := by
  have bp : 0 < b := by omega
  induction t generalizing y with
  | zero => omega
  | succ t ih =>
    obtain ⟨q,r,hq,rp,rl,be,de⟩ := leading step hb hy yl
    let R := ∑ i ∈ Finset.range (down (t+1) y), b^i
    have e : b^(t+1)*y = b^t*((t+1)*q)+b^t*r := by
      rw [pow_succ,Nat.mul_assoc,be,Nat.mul_add]
    have P : 0 < b^t := by positivity
    have sub : (∃ u < b^t, (∑ i ∈ Finset.range t, b^i * (u / b^i))+R=b^t*r) ∧
        (∀ u < b^t, (∑ i ∈ Finset.range t, b^i * (u / b^i)) < b^t*r → (∑ i ∈ Finset.range t, b^i * (u / b^i))+R ≤ b^t*r) := by
      by_cases hi : r=t+1
      · rw [if_pos hi] at de
        have er : R = b^t+(∑ i ∈ Finset.range t, b^i) := by
          unfold R
          rw [de,Finset.sum_range_succ,add_comm]
        rw [hi,er]
        constructor
        · refine ⟨b^t-1,by omega,?_⟩
          linarith only [weight_max (t:=t) hb]
        intro u hu _
        linarith only [weight_upper hb hu]
      rw [if_neg hi] at de
      unfold R
      rw [de]
      exact ih rp (by omega)
    obtain ⟨⟨v,hv,ve⟩,all⟩ := sub
    have rb : R ≤ b^t*r := by omega
    constructor
    · refine ⟨b^t*q+v,?_,?_⟩
      · have le := Nat.mul_le_mul_left (b^t) (show q+1 ≤ b from hq)
        rw [Nat.mul_add,Nat.mul_one] at le
        rw [pow_succ]
        omega
      rw [weight_cut hv,e, Nat.add_assoc]
      exact congrArg (_ + ·) ve
    intro p _ cut
    let w := p/b^t
    let u := p%b^t
    have hu : u < b^t := Nat.mod_lt _ P
    have eq : p = b^t*w+u := (Nat.div_add_mod _ _).symm
    have bnd : b^t*r ≤ b^t*(t+1) := Nat.mul_le_mul_left _ rl
    rw [eq,weight_cut hu,e] at cut ⊢
    change b^t*((t+1)*w)+(∑ i ∈ Finset.range t, b^i * (u / b^i))+R ≤ _
    rcases lt_trichotomy w q with h|h|h
    · have le := Nat.mul_le_mul_left (b^t) (Nat.mul_le_mul_left (t+1) (show w+1 ≤ q from h))
      rw [Nat.mul_add (t+1),Nat.mul_one,Nat.mul_add] at le
      have wu := weight_upper hb hu
      rw [mul_comm t] at wu
      rw [Nat.mul_add,Nat.mul_one] at le
      omega
    · rw [h] at cut ⊢
      have v := all u hu (by omega)
      omega
    have le := Nat.mul_le_mul_left (b^t) (Nat.mul_le_mul_left (t+1) (show q+1 ≤ w from h))
    rw [Nat.mul_add (t+1),Nat.mul_one,Nat.mul_add] at le
    omega

theorem least_run {h : ℕ} (hh : 0 < h) (run : ℕ → ℕ) :
    let k := Nat.rec (motive := fun _ => ℕ) (run h) (fun i m => min m (run (i+1))) h
    (∃ y, 0 < y ∧ y ≤ h ∧ run y = k) ∧ (∀ y, 0 < y → y ≤ h → k ≤ run y) := by
  let f := Nat.rec (motive := fun _ => ℕ) (run h) (fun i m => min m (run (i+1)))
  have aux (s : ℕ) (hs : s ≤ h) :
      (∃ y, 0 < y ∧ y ≤ h ∧ run y = f s) ∧ (∀ y, 0 < y → y ≤ s → f s ≤ run y) := by
    induction s with
    | zero => exact ⟨⟨h,hh,le_refl _,rfl⟩,by intros; omega⟩
    | succ s ih =>
      obtain ⟨⟨u,up,ul,ue⟩,mn⟩ := ih (by omega)
      have e : f (s+1)=min (f s) (run (s+1)) := rfl
      rw [e]
      constructor
      · rcases le_total (f s) (run (s+1)) with l|l
        · exact ⟨u,up,ul,ue.trans (min_eq_left l).symm⟩
        exact ⟨s+1,Nat.succ_pos s,hs,(min_eq_right l).symm⟩
      intro y yp yl
      by_cases eq : y=s+1
      · rw [eq]; exact min_le_right _ _
      exact le_trans (min_le_left _ _) (mn y yp (by omega))
  exact aux h (le_refl _)

theorem down_bound {b t : ℕ} {down : ℕ → ℕ → ℕ}
    (step : ∀ i u, down (i+1) u =
      if b*u%(i+1)=0 then i+1 else down i (b*u%(i+1))) (ht : 0 < t) (y : ℕ) :
    0 < down t y ∧ down t y ≤ t := by
  induction t generalizing y with
  | zero => omega
  | succ t ih =>
    rw [step]
    split
    · omega
    next he =>
      have p := Nat.pos_of_ne_zero he
      have l := Nat.mod_lt (b*y) (by omega : 0 < t+1)
      obtain ⟨lp,lu⟩ := ih (by omega) (b*y%(t+1))
      omega

theorem rep_pos {b t : ℕ} (ht : 0 < t) : 0 < ∑ i ∈ Finset.range t, b^i := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [rep_low]
  omega

/-- The maximum is an actual word image. No scan through b^h words is needed. -/
theorem peak {b h : ℕ} {down : ℕ → ℕ → ℕ}
    (step : ∀ i u, down (i+1) u =
      if b*u%(i+1)=0 then i+1 else down i (b*u%(i+1))) (hb : 1 < b) (hh : 0 < h) :
    let k := Nat.rec (motive := fun _ => ℕ) (down h h) (fun i m => min m (down h (i+1))) h
    let M := b^h - ∑ i ∈ Finset.range k, b^i
    let A := fun a : ℕ => ∃ p < b^h,
      (∑ i ∈ Finset.range h, b^i * (p / b^i)) % b^h = a
    0 < M ∧ A M ∧ ∀ a, A a → a ≤ M := by
  intro k M A
  obtain ⟨⟨y,yp,yl,ye⟩,mn⟩ := least_run hh (down h)
  change down h y = k at ye
  obtain ⟨kp,kl⟩ := down_bound step hh y
  rw [ye] at kp kl
  have bp : 0 < b := by omega
  have P : 0 < b^h := by positivity
  have rp := rep_pos (b:=b) kp
  have rl := (rep_lt hb k).trans_le (Nat.pow_le_pow_right bp kl)
  refine ⟨Nat.sub_pos_of_lt rl,?_,?_⟩
  · obtain ⟨p,pl,e⟩ := (nearest step hb yp yl).1
    rw [ye] at e
    obtain ⟨t,te⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt yp)
    rw [te,Nat.mul_succ] at e
    have w : (∑ i ∈ Finset.range h, b^i * (p / b^i)) = M+b^h*t := by
      unfold M
      omega
    refine ⟨p,pl,?_⟩
    rw [w,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold M; omega : M < b^h)]
  rintro a ⟨p,pl,rfl⟩
  let W := ∑ i ∈ Finset.range h, b^i * (p / b^i)
  have hi : W < h*b^h := by
    have w := weight_upper hb pl
    have := rep_pos (b:=b) hh
    unfold W
    omega
  have ql : W/b^h+1 ≤ h := (Nat.div_lt_iff_lt_mul P).mpr hi
  have rem := Nat.div_add_mod W (b^h)
  have lt := Nat.mod_lt W P
  have l : W < b^h*(W/b^h+1) := by rw [Nat.mul_succ]; omega
  have cut := (nearest step hb (Nat.succ_pos _) ql).2 p pl l
  rw [Nat.mul_succ] at cut
  have r := rep_monotone b (mn _ (Nat.succ_pos _) ql)
  change (∑ i ∈ Finset.range k, b^i) ≤ _ at r
  change W%b^h ≤ M
  unfold M
  change W + _ ≤ _ at cut
  omega

/-! ## Termination from the maximum and the collisions -/

theorem shift (b n x j k : ℕ) :
    rumorSeq b n x (j+k) = rumorSeq b (n+j) (rumorSeq b n x j) k :=
  (OMA.R_oeis_a177356_R2.restart b n x j k).symm

theorem zero (b n t : Nat) : rumorSeq b n 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]

/-- If two states differ by a multiple of b^h on entry to layer b^(h+1),
    their next states coincide. -/
theorem reduce_before_power {b m h : ℕ} (hm : m+1 = b^(h+1)) (z s : ℕ) :
    rumorSeq b m z (s+1) = rumorSeq b m (z%b^h) (s+1) := by
  have e : rumorSeq b m z 1 = rumorSeq b m (z%b^h) 1 := by
    rw [rumorSeq,rumorSeq,rumorSeq,rumorSeq,show 0+1+m=b^(h+1) by omega,
      pow_succ',Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  rw [Nat.add_comm s,shift,shift b m (z%b^h) 1 s,e]

theorem long_power {b : ℕ} (hb : 1 < b) (h : ℕ) : h+h+2 ≤ b^(h+1) := by
  induction h with
  | zero => rw [pow_one]; exact hb
  | succ h ih =>
    have m := Nat.mul_le_mul_left (b^(h+1)) (show 2 ≤ b from hb)
    rw [pow_succ _ (h+1)]
    omega

theorem hit_from_collision {b n a u : ℕ}
    (meet : ∃ j, rumorSeq b n a j = rumorSeq b n u j)
    (dies : ∃ m, rumorSeq b n u m = 0) : ∃ m, rumorSeq b n a m = 0 := by
  obtain ⟨j,e⟩ := meet
  obtain ⟨m,z⟩ := dies
  refine ⟨j+m,?_⟩
  rw [shift,e,← shift,Nat.add_comm j,shift,z,zero]

/-- Strong induction on the distance to the maximum. -/
theorem all_hits {b n M : ℕ} {A : ℕ → Prop}
    (hm : A M) (bound : ∀ a, A a → a ≤ M) (base : ∃ j, rumorSeq b n M j = 0)
    (merge : ∀ a, 0 < a → A a → (∃ u, a < u ∧ A u) →
      ∃ u, a < u ∧ A u ∧ ∃ j, rumorSeq b n a j = rumorSeq b n u j)
    (a : ℕ) (ha : A a) : ∃ m, rumorSeq b n a m = 0 := by
  generalize he : M-a = d
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases az : a=0
    · exact ⟨0,az⟩
    by_cases am : a=M
    · exact am.symm ▸ base
    have al := bound a ha
    obtain ⟨u,au,hu,e⟩ := merge a (by omega) ha ⟨M,by omega,hm⟩
    have ul := bound u hu
    exact hit_from_collision e (ih (M-u) (by omega) u hu rfl)

/-- Once a power beyond the initial layer satisfies both conditions,
    every trajectory that had time to supply the h digits terminates. -/
theorem higher (one : H1) (two : H2) (b n z : ℕ) (hb : 3 ≤ b) :
    ∃ m, rumorSeq b n z m = 0 := by
  obtain ⟨H,merge⟩ := two b hb
  obtain ⟨h,hl,base⟩ := one b hb (max H (n+1))
  have hp : 0 < h := by omega
  have bp : 1 < b := by omega
  let down := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun t prev y => if b*y % (t+1) = 0 then t+1 else prev (b*y % (t+1)))
  have step (i u : ℕ) : down (i+1) u =
      if b*u%(i+1)=0 then i+1 else down i (b*u%(i+1)) := rfl
  obtain ⟨_,hm,bound⟩ := peak step bp hp
  have stop := all_hits hm bound base (merge h (by omega))
  have big := long_power bp h
  let N := b^(h+1)-h-1
  have Ne : N+h+1=b^(h+1) := by dsimp [N]; omega
  have nN : n < N := by omega
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show N-n ≠ 0 by omega)
  let x := rumorSeq b n z (j+1)
  have jn : n+(j+1)=N := by omega
  have xl : x ≤ N := by
    unfold x
    rw [rumorSeq]
    exact (Nat.le_of_lt (Nat.mod_lt _ (by omega : 0 < j+1+n))).trans (by omega)
  have mem := (image_iff (a:=rumorSeq b N x h % b^h) bp Ne).mp ⟨x,xl,rfl⟩
  obtain ⟨m,me⟩ := stop _ mem
  rw [show b^(h+1)-1=N+h by omega] at me
  refine ⟨(j+1)+(h+(m+1)),?_⟩
  rw [shift,jn]
  change rumorSeq b N x (h+(m+1)) = 0
  rw [shift,reduce_before_power Ne,shift,me,zero]

theorem main : H1 → H2 → OMA.R_oeis_a177356_R2.H2 := by
  intro one two b n z hb _ _ _ _ _
  exact higher one two b n z hb

end OMA.R_oeis_a177356_R2_H2_R2
