import OMAReductions.R_oeis_a335898_R2

/-!
# Sufficient conditions for quotient crossings in A335898

Credit: @winsid96. Source: https://oeis.org/A335898.
The parent reduction is by @formal-proof-notes. The band argument and
even scaling build on @connoranderson's PR #262882. See also #163548
by @jh005479-sudo for the recurrence and growth bounds.

At every power of two W ≥ 8, family gives at least 1 + floor(W/6)
distinct crossing witnesses. They are spaced by 6W in the sequence.
Iteration in many_crossings gives at least 2^(m(m+1)/2) witnesses at
W = 2^(k+m) whenever k ≥ 2 and k+m+1 ≤ k(k+1)/2.
For interior heights r the certificate in force_pair uses only the
prefix through 2q+1 to force a pair at 2r(q+1)-1 and 2r(q+1).
The hypotheses about odd rises and the existence of such certificates
remain open. The certificate is sufficient and may fail at a valid pair.
-/

namespace OMA.R_oeis_a335898_R2_H2_R1

open OMA.S_oeis_a335898 OMA.R_oeis_a335898_R2

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/reductions/oeis-a335898.R1.H1.R1.lean#L52-L95 (via LTS Wiki)
theorem extend {v L R P : ℕ} (hv : 4 ≤ v) (hP : 1 ≤ P) (hPL : P ≤ L)
    (hR : 2*L ≤ R) (hRL : R ≤ 2*v*L) (hc : 2*v*P < R)
    (past : ∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v)
    (flat : ∀ n, L ≤ n → n ≤ R → a n = v) :
    ∀ m, L ≤ m → m ≤ 2*v*(R+1) →
      v ≤ a m ∧ a m ≤ 2*v ∧ (2*v*L+2 ≤ m → a m = 2*v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lm mr
    by_cases h : m ≤ R
    · rw [flat m lm h]
      refine ⟨le_rfl, by omega, ?_⟩
      intro g
      omega
    have child (j : ℕ) (hj : m ≤ j+2) (jm : j < m) :
        v ≤ 2*a (j / a j) ∧ a (j / a j) ≤ v ∧
          (2*v*L+2 ≤ m → a (j / a j) = v) := by
      obtain ⟨lo,hi,eqn⟩ := ih j jm (by omega) (by omega)
      have hp : 0 < a j := by omega
      have jl : P ≤ j / a j := by
        apply (Nat.le_div_iff_mul_le hp).mpr
        calc
          P * a j ≤ P * (2*v) := Nat.mul_le_mul_left _ hi
          _ ≤ j := by rw [Nat.mul_comm]; omega
      have jr : j / a j ≤ R := by
        apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        by_cases h' : 2*v*L+2 ≤ j
        · rw [eqn h', Nat.mul_comm]
          exact lt_of_lt_of_le jm mr
        · calc
            j < (2*L+1)*v := by rw [add_mul, one_mul, show 2*L*v = 2*v*L by ring]; omega
            _ ≤ (R+1)*a j := Nat.mul_le_mul (by omega) lo
      refine ⟨(past _ jl jr).1, (past _ jl jr).2, fun hm => flat _ ?_ jr⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      calc
        L * a j ≤ L * (2*v) := Nat.mul_le_mul_left _ hi
        _ ≤ j := by rw [Nat.mul_comm]; omega
    obtain ⟨k, hk⟩ : ∃ k, m = k+3 := ⟨m-3, by omega⟩
    obtain ⟨l₁,u₁,e₁⟩ := child (k+2) (by omega) (by omega)
    obtain ⟨l₂,u₂,e₂⟩ := child (k+1) (by omega) (by omega)
    rw [hk, recurrence]
    exact ⟨by omega, by omega, fun hm => by rw [e₁ (by omega), e₂ (by omega)]; omega⟩

theorem lookup_sum {n : ℕ} (hn : 2 ≤ n) :
    a (n+1) = a (n/a n) + a ((n-1)/a (n-1)) := by
  simpa only [show n-2+3=n+1 by omega, show n-2+2=n by omega,
    show n-2+1=n-1 by omega] using recurrence (n-2)

theorem boundary {d q : ℕ} (hd : 2 ≤ d) :
    (d*(q+1)-1)/d = q ∧ (d*(q+1))/d = q+1 := by
  refine ⟨?_, Nat.mul_div_cancel_left _ (by omega)⟩
  rw [Nat.mul_comm d, Nat.succ_mul]
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.succ_mul]; omega)))
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))

-- The induction refines the band construction of PR #262882 by @connoranderson.
theorem advance {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1) :
    let P := L
    let L := 2*v*L+2
    let R := 2*v*(R+1)
    let v := 2*v
    4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1 := by
  obtain ⟨hv,hp,hpl,hvl,hl,hr,hc,past,flat,jump⟩ := B
  have ex := extend hv hp hpl hl hr hc past flat
  have big := Nat.mul_le_mul_left (2*v) (show 2*L+1 ≤ R+1 by omega)
  have h₁ : L ≤ 2*v*L := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : 2*v ≤ 2*v*L := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 2*(2*v*L+2) ≤ 2*v*(R+1) := by nlinarith only [big,hv]
  refine ⟨by omega, by omega, by omega, by omega, h₃, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := Nat.mul_le_mul_left (2*v) (show R+1 ≤ 2*(2*v*L+2) by omega)
    nlinarith only [hm]
  · nlinarith only [h₃]
  · intro n hn hn'
    obtain ⟨lo,hi,_⟩ := ex n hn hn'
    omega
  · intro n hn hn'
    exact (ex n (by omega) hn').2.2 hn
  · let x := 2*v*(R+1)
    have h : 2*v*L+2 ≤ x-1 := by unfold x; omega
    have l : a (x-1) = 2*v := (ex _ (by omega) (Nat.sub_le x 1)).2.2 h
    have r : a x = 2*v := (ex _ (by omega) le_rfl).2.2 (by omega)
    obtain ⟨e,f⟩ := boundary (q := R) (show 2 ≤ 2*v by omega)
    change a (2*v*(R+1)+1) = 2*v+1
    unfold x at l r
    rw [lookup_sum (by omega), l, r, e, f, jump, flat R (by omega) le_rfl]
    omega

theorem power_band (k : ℕ) (hk : 2 ≤ k) :
    let v := 2^k
    ∃ P L R : ℕ, 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨3,14,28,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,?_,?_,by decide +kernel⟩
    · intro n h1 h2
      interval_cases n <;> decide +kernel
    · intro n h1 h2
      interval_cases n <;> decide +kernel
  | succ k hk ih =>
    obtain ⟨P,L,R,B⟩ := ih
    rw [pow_succ, Nat.mul_comm]
    exact ⟨L,2*2^k*L+2,2*2^k*(R+1),advance B⟩

end

section

theorem outer_bounds {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    {j : ℕ} (hj : 2*v*L+2 ≤ j) (hu : j ≤ 4*v*(2*v*(R+1)+1)) :
    2*v ≤ a j ∧ a j ≤ 4*v := by
  obtain ⟨hv,hp,hpl,_,hl,hr,hc,past,flat,_⟩ := advance B
  obtain ⟨u,w,_⟩ := extend hv hp hpl hl hr hc past flat j hj
    (by rw [show 2*(2*v) = 4*v by ring]; exact hu)
  exact ⟨u, by omega⟩

/-- In a short initial part of the transition the lookup above a high
child depends only on whether the denominator equals twice the old height. -/
theorem remote_cell {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    {q j : ℕ} (hq : R ≤ q) (near : 2*v*(q-R+1) ≤ R) (hit : a (q+1) = v+1)
    (lo : 2*v*(q+1) ≤ j) (hi : j < 2*v*(q+1)+2*v) :
    a (j/a j) = if a j = 2*v then v+1 else v := by
  have bounds := @outer_bounds _ _ _ _ B
  obtain ⟨hv,_,_,hvl,hl,_,_,_,flat,_⟩ := B
  have far := Nat.mul_le_mul_left (2*v) (show 2*L+1 ≤ q+1 by omega)
  have step : 2*v*L+2 ≤ j := by nlinarith only [far,lo,hv]
  have top : j < 2*v*(R+1)+R := by
    rw [show q+1 = R+(q-R+1) by omega, Nat.mul_add] at hi
    rw [Nat.mul_add]
    omega
  have cap : j ≤ 4*v*(2*v*(R+1)+1) := by
    have g := Nat.mul_le_mul_right (2*v*(R+1)) (show 2 ≤ 4*v by omega)
    have h := Nat.mul_le_mul_left (R+1) (show 1 ≤ 2*v by omega)
    nlinarith only [g,top,h,hv]
  obtain ⟨dl,du⟩ := bounds step cap
  split
  next e =>
    rw [e, show j/(2*v) = q+1 from le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        rw [Nat.succ_mul, Nat.mul_comm (q+1)]; exact hi)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact lo))]
    exact hit
  next e =>
    apply flat
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      have g := Nat.mul_le_mul_left L du
      nlinarith only [far,lo,g,hv]
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      have g := Nat.mul_le_mul_left (R+1) (show 2*v+1 ≤ a j by omega)
      nlinarith only [g,top]

theorem cell {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    {j : ℕ} (lo : 2*v*(R+1) ≤ j) (hi : j < 2*v*(R+1)+2*v) :
    a (j/a j) = if a j = 2*v then v+1 else v := by
  have hvl := B.2.2.2.1
  have hl := B.2.2.2.2.1
  exact remote_cell B le_rfl (by rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]; omega)
    B.2.2.2.2.2.2.2.2.2 lo hi

/-- The first post-plateau cell repeats the pattern W, W+1, W+1. -/
theorem triples {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    (i : ℕ) (hi : 3*i < 2*v) :
    let q := 2*v*(R+1)+3*i
    a q = 2*v ∧ a (q+1) = 2*v+1 := by
  let X := 2*v*(R+1)
  have hv := B.1
  have hX : 2 ≤ X := by
    have : 2*v ≤ 2*v*(R+1) := Nat.le_mul_of_pos_right (2*v) (by omega)
    unfold X
    omega
  induction i with
  | zero =>
    obtain ⟨_,_,_,_,h,_,_,_,f,g⟩ := advance B
    simp only [Nat.mul_zero, Nat.add_zero]
    exact ⟨f _ (by omega) le_rfl, g⟩
  | succ i ih =>
    let q := X+3*i
    obtain ⟨h0,h1⟩ := ih (by omega)
    change a q = 2*v at h0
    change a (q+1) = 2*v+1 at h1
    have hq : 2 ≤ q := by unfold q; omega
    have look (n : ℕ) (b : q ≤ n) (c : n ≤ q+3) :
        a (n/a n) = if a n = 2*v then v+1 else v :=
      cell B (by change X ≤ n; unfold q at b; omega)
        (by change n < X+2*v; unfold q at c; omega)
    have step (n : ℕ) (b : q+1 ≤ n) (c : n ≤ q+3) :
        a (n+1) = (if a n = 2*v then v+1 else v) +
          (if a (n-1) = 2*v then v+1 else v) := by
      rw [lookup_sum (by omega), look n (by omega) c, look (n-1) (by omega) (by omega)]
    have h2 : a (q+2) = 2*v+1 := by
      have h := step (q+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel,h0,h1,if_neg (by omega),if_pos rfl] at h
      exact h.trans (by omega)
    have h3 : a (q+3) = 2*v := by
      have h := step (q+2) (by omega) (by omega)
      rw [show q+2-1 = q+1 by omega,h1,h2,if_neg (by omega)] at h
      exact h.trans (by omega)
    have h4 := step (q+3) (by omega) (by omega)
    rw [show q+3-1 = q+2 by omega,h2,h3,if_pos rfl,if_neg (by omega)] at h4
    change a (X+3*(i+1)) = 2*v ∧ a (X+3*(i+1)+1) = 2*v+1
    rw [show X+3*(i+1) = q+3 by unfold q; omega]
    exact ⟨h3,by omega⟩

end

section

/-- Enclose the quotient lookups on a short window. The first two rows
must allow every denominator in the band. Each later row only has to
allow sums admitted by the two previous rows. -/
theorem force_pair {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    {r x : ℕ} (cap : x ≤ 4*v*(2*v*(R+1)+1))
    (cert : ∃ (s : ℕ) (lo hi : ℕ → ℕ), 2*v*L+2 ≤ s ∧ s+3 ≤ x ∧ x ≤ s+2*r ∧
    (∀ j d, s ≤ j → j < x → 2*v ≤ d → d ≤ 4*v →
      (s+2 ≤ j → lo (j-1)+lo (j-2) ≤ d ∧ d ≤ hi (j-1)+hi (j-2)) →
      lo j ≤ a (j/d) ∧ a (j/d) ≤ hi j) ∧
    (∀ j, x ≤ j+3 → j < x → lo j = r ∧ hi j = r)) :
    a (x-1) = 2*r ∧ a x = 2*r := by
  obtain ⟨s,lo,hi,hs,hx,_,step,last⟩ := cert
  have rows (j : ℕ) (hj : s ≤ j) (jt : j < x) :
      lo j ≤ a (j/a j) ∧ a (j/a j) ≤ hi j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain ⟨l,u⟩ := outer_bounds B (hs.trans hj) (jt.le.trans cap)
      apply step j (a j) hj jt l u
      intro h
      obtain ⟨l1,u1⟩ := ih (j-1) (by omega) (by omega) (by omega)
      obtain ⟨l2,u2⟩ := ih (j-2) (by omega) (by omega) (by omega)
      have e := lookup_sum (n := j-1) (by omega)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_sub] at e
      change a j = a ((j-1)/a (j-1)) + a ((j-2)/a (j-2)) at e
      omega
  have endrow (j : ℕ) (hj : x ≤ j+3) (jt : j < x) : a (j/a j) = r := by
    obtain ⟨l,u⟩ := rows j (by omega) jt
    obtain ⟨a₁,a₂⟩ := last j hj jt
    omega
  have finish (j : ℕ) (u : x ≤ j+2) (w : j < x) : a (j+1) = 2*r := by
    rw [lookup_sum (by omega), endrow j (by omega) w, endrow (j-1) (by omega) (by omega)]
    omega
  have f := finish (x-2) (by omega) (by omega)
  have g := finish (x-1) (by omega) (by omega)
  rw [show x-2+1=x-1 by omega] at f
  rw [Nat.sub_add_cancel (by omega)] at g
  exact ⟨f,g⟩

/-- A rise in the first part of a transition admits a certificate
of length three with both bounds constant. -/
theorem early_pair {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    {q : ℕ} (lr : R ≤ q) (ur : 2*v*(q-R) ≤ R) (hit : a q = v) :
    a (2*v*(q+1)-1) = 2*v ∧ a (2*v*(q+1)) = 2*v := by
  have hv := B.1
  have hl := B.2.2.2.2.1
  have flat := B.2.2.2.2.2.2.2.2.1
  let x := 2*v*(q+1)
  have far := Nat.mul_le_mul_left (2*v) (show 2*L+1 ≤ q+1 by omega)
  have core : 4*v*L+2*v ≤ x := by unfold x; nlinarith only [far]
  have uh : x ≤ 2*v*(R+1)+R := by
    rw [Nat.mul_sub] at ur
    unfold x
    rw [Nat.mul_add, Nat.mul_add (2*v) R]
    omega
  have ss : 2*v*L+2 ≤ x-3 := by
    have : 4*v*L = 2*(2*v*L) := by ring
    omega
  apply force_pair B (r := v)
  · have g := Nat.mul_le_mul_left (R+1) (show 1 ≤ 2*v by omega)
    have h := Nat.mul_le_mul_right (2*v*(R+1)+1) (show 2 ≤ 4*v by omega)
    change x ≤ _
    nlinarith only [uh,g,h]
  refine ⟨x-3, fun _ => v, fun _ => v, ss, by omega, by omega, ?_, fun _ _ _ => ⟨rfl,rfl⟩⟩
  intro j d hj jt dl du _
  change j < x at jt
  have left : L ≤ j/d := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      L*d ≤ L*(4*v) := Nat.mul_le_mul_left _ du
      _ ≤ j := by rw [Nat.mul_comm]; omega
  suffices h : a (j/d) = v from ⟨h.ge,h.le⟩
  rcases dl.eq_or_lt with e|e
  · subst d
    have eq : j/(2*v) = q := by
      apply le_antisymm
      · apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
        rw [Nat.mul_comm]
        exact jt
      · apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have xe : x = q*(2*v)+2*v := by unfold x; ring
        omega
    rw [eq,hit]
  · apply flat _ left
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have g := Nat.mul_le_mul_left (R+1) (show 2*v+1 ≤ d by omega)
    nlinarith only [g,uh,jt]

end

section

/-- At height W = 2v there are lifts spaced by three quotient indices
for every i with 6i ≤ W. The lifted positions are spaced by 6W. -/
theorem family {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    (i : ℕ) (hi : 6*i ≤ 2*v) :
    let W := 2*v
    let q := W*(R+1)+3*i
    a q = W ∧ a (q+1) = W+1 ∧
      a (2*W*(q+1)-1) = 2*W ∧ a (2*W*(q+1)) = 2*W := by
  have hv := B.1
  have hvl := B.2.2.2.1
  have hl := B.2.2.2.2.1
  obtain ⟨l,u⟩ := triples B i (by omega)
  refine ⟨l,u,early_pair (advance B) (by omega) ?_ l⟩
  rw [Nat.add_sub_cancel_left]
  have h := Nat.mul_le_mul_left (2*v) (show 6*i ≤ R+1 by omega)
  nlinarith only [h]

theorem powers (k : ℕ) (hk : 2 ≤ k) :
    let r := 2^k
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a (2*r*(q+1)-1) = 2*r ∧ a (2*r*(q+1)) = 2*r := by
  obtain ⟨P,L,R,B⟩ := power_band k hk
  have h := B.2.2.2.2.1
  have f := B.2.2.2.2.2.2.2.2.1 R (by omega) le_rfl
  exact ⟨R,f,B.2.2.2.2.2.2.2.2.2,early_pair B le_rfl (by simp) f⟩

theorem prefix_only {v r q j d : ℕ} (hr : r < 2*v) (hd : 2*v ≤ d)
    (hj : j < 2*r*(q+1)) : j/d < 2*(q+1) := by
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  have g := Nat.mul_le_mul_right (q+1) (show r ≤ d by omega)
  nlinarith only [g,hj]

theorem even_rise {q r : ℕ} (hr : 2 ≤ r)
    (l : a q = r) (u : a (q+1) = r+1)
    (f : a (2*r*(q+1)-1) = 2*r) (g : a (2*r*(q+1)) = 2*r) :
    a (2*r*(q+1)+1) = 2*r+1 := by
  obtain ⟨left,right⟩ := boundary (q := q) (show 2 ≤ 2*r by omega)
  have h : 2*r ≤ 2*r*(q+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [lookup_sum (by omega), g, f, left, right, l, u]
  omega

theorem small (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 3) :
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a (2*r*(q+1)-1) = 2*r ∧ a (2*r*(q+1)) = 2*r := by
  rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
  · exact ⟨6, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩

end

section

/-- Split the quotient block into disjoint triples after two initial
positions. Each triple contains the start of a new rise. -/
theorem child {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    {q i : ℕ} (hq : R ≤ q) (near : 2*v*(q-R+1) ≤ R) (hit : a (q+1) = v+1)
    (hi : 3*i+5 ≤ 2*v) :
    ∃ y, 2*v*(q+1)+3*i+2 ≤ y ∧ y ≤ 2*v*(q+1)+3*i+4 ∧
      a y = 2*v ∧ a (y+1) = 2*v+1 := by
  let z := 2*v*(q+1)+3*i
  have look (j : ℕ) (l : z ≤ j) (u : j ≤ z+4) :
      a (j/a j) = if a j = 2*v then v+1 else v :=
    remote_cell B hq near hit (by unfold z at l; omega) (by unfold z at u; omega)
  have one : ∃ y, z+2 ≤ y ∧ y ≤ z+4 ∧ a y = 2*v := by
    by_cases h : a (z+2) = 2*v
    · exact ⟨z+2,le_rfl,by omega,h⟩
    by_cases g : a (z+3) = 2*v
    · exact ⟨z+3,by omega,by omega,g⟩
    refine ⟨z+4,by omega,le_rfl,?_⟩
    have t := lookup_sum (n := z+3) (by omega)
    rw [show z+3-1=z+2 by omega, look (z+3) (by omega) (by omega),
      look (z+2) (by omega) (by omega),if_neg g,if_neg h] at t
    exact t.trans (by omega)
  obtain ⟨y,l,u,e⟩ := one
  refine ⟨y,l,u,e,?_⟩
  have hqv : 2*v ≤ 2*v*(q+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hz : 1 ≤ z := by unfold z; omega
  have h := lookup_sum (n := y-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), e, Nat.sub_sub] at h
  have floor₂ : v ≤ a ((y-2)/a (y-2)) := by
    rw [look (y-2) (by omega) (by omega)]
    split <;> omega
  have floor₁ : v ≤ a ((y-1)/a (y-1)) := by
    rw [look (y-1) (by omega) (by omega)]
    split <;> omega
  change 2*v = a ((y-1)/a (y-1)) + a ((y-2)/a (y-2)) at h
  rw [lookup_sum (by omega),look y (by omega) u,if_pos e]
  omega

/-- The relative distance from the right edge does not increase when
one takes a child. This keeps all descendants in the range of early_pair. -/
theorem keep_near {v R q y D : ℕ} (hq : R ≤ q) (near : D*(q-R+1) ≤ R)
    (l : 2*v*(q+1) ≤ y) (u : y < 2*v*(q+1)+2*v) :
    2*v*(R+1) ≤ y ∧ D*(y-2*v*(R+1)+1) ≤ 2*v*(R+1) := by
  have h := Nat.mul_le_mul_left (2*v) (show R+1 ≤ q+1 by omega)
  refine ⟨h.trans l, ?_⟩
  have d : y-2*v*(R+1)+1 ≤ 2*v*(q-R+1) := by
    rw [show q+1 = R+1+(q-R) by omega, Nat.mul_add] at u
    rw [Nat.mul_add (2*v) (q-R),Nat.mul_one]
    omega
  have a₁ := Nat.mul_le_mul_left D d
  have a₂ := Nat.mul_le_mul_left (2*v) near
  nlinarith only [a₁,a₂]

end

section

theorem multiply_rises {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    {N D b : ℕ} (scale : 2*v ≤ D) (bp : 0 < b) (size : 3*b+2 ≤ 2*v)
    (f : ℕ → ℕ) (old : (∀ i j, i < j → j < N → f i < f j) ∧
    ∀ i, i < N → R ≤ f i ∧ D*(f i-R+1) ≤ R ∧ a (f i) = v ∧ a (f i+1) = v+1) :
    let N := N*b
    let R := 2*v*(R+1)
    let v := 2*v
    ∃ f : ℕ → ℕ, (∀ i j, i < j → j < N → f i < f j) ∧
    ∀ i, i < N → R ≤ f i ∧ D*(f i-R+1) ≤ R ∧ a (f i) = v ∧ a (f i+1) = v+1 := by
  have splitIndex (i : ℕ) (h : i < N*b) : i/b < N :=
    (Nat.div_lt_iff_lt_mul bp).mpr h
  let z (i : ℕ) := 2*v*(f (i/b)+1)+3*(i%b)
  have make (i : ℕ) : ∃ y : ℕ, i < N*b →
      z i+2 ≤ y ∧ y ≤ z i+4 ∧ a y = 2*v ∧ a (y+1) = 2*v+1 := by
    by_cases h : i < N*b
    · obtain ⟨l,u,_,e⟩ := old.2 _ (splitIndex i h)
      have small := (Nat.mul_le_mul_right _ scale).trans u
      have hmod := Nat.mod_lt i bp
      obtain ⟨y,w⟩ := child B l small e (i := i%b) (by omega)
      exact ⟨y,fun _ => w⟩
    · exact ⟨0,fun w => (h w).elim⟩
  choose g hg using make
  refine ⟨g,?_,?_⟩
  · intro i j ij bound
    obtain ⟨li,ui,_,_⟩ := hg i (ij.trans bound)
    obtain ⟨lj,uj,_,_⟩ := hg j bound
    unfold z at ui lj
    have idiv : i/b ≤ j/b := Nat.div_le_div_right ij.le
    rcases idiv.eq_or_lt with h|h
    · have u := Nat.mod_add_div i b
      have w := Nat.mod_add_div j b
      rw [h] at u ui
      omega
    · have strict := old.1 _ _ h (splitIndex j bound)
      have m := Nat.mul_le_mul_left (2*v)
        (show f (i/b)+1+1 ≤ f (j/b)+1 by omega)
      rw [Nat.mul_add (2*v) (f (i/b)+1),Nat.mul_one] at m
      have hi := Nat.mod_lt i bp
      omega
  · intro i hi
    obtain ⟨l,u,_,_⟩ := old.2 _ (splitIndex i hi)
    obtain ⟨li,ui,x,w⟩ := hg i hi
    unfold z at li ui
    have hm := Nat.mod_lt i bp
    have h := keep_near (v := v) (y := g i) l u (by omega) (by omega)
    exact ⟨h.1,h.2,x,w⟩

end

section

theorem triangle (i : ℕ) :
    (i+1)*(i+1+1)/2 = i*(i+1)/2+(i+1) := by
  rw [show (i+1)*(i+1+1) = i*(i+1) + 2*(i+1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

theorem large_band (k : ℕ) (hk : 2 ≤ k) :
    let v := 2^k
    ∃ P L R : ℕ, 2^(k*(k+1)/2) ≤ R ∧ (4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨P,L,R,B⟩ := power_band 2 le_rfl
    have hvl := B.2.2.2.1
    have hl := B.2.2.2.2.1
    exact ⟨P,L,R,by norm_num at hvl ⊢; omega,B⟩
  | succ k hk ih =>
    obtain ⟨P,L,R,lb,B⟩ := ih
    refine ⟨L,2*2^k*L+2,2*2^k*(R+1),?_,?_⟩
    · rw [triangle, pow_add, Nat.mul_comm, pow_succ, Nat.mul_comm (2^k) 2]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [pow_succ, Nat.mul_comm (2^k) 2]
      exact advance B

/-- At step m+1 use 2^(m+1) disjoint triples above each of the
previous rises. Reserve the final scale D throughout the induction. -/
theorem tower {v P L R : ℕ} (B : 4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1)
    (m D : ℕ) (big : 2*(v*2^m) ≤ D) (start : D ≤ R) :
    let v := v*2^m
    let N := 2^(m*(m+1)/2)
    ∃ (P L R : ℕ) (f : ℕ → ℕ), (4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
    (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
    (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1) ∧
      ((∀ i j, i < j → j < N → f i < f j) ∧
        ∀ i, i < N → R ≤ f i ∧ D*(f i-R+1) ≤ R ∧ a (f i) = v ∧ a (f i+1) = v+1) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.mul_one, Nat.zero_mul, Nat.zero_div]
    have hl := B.2.2.2.2.1
    exact ⟨P,L,R,fun _ => R,B,fun _ _ _ _ => by omega,fun _ _ =>
      ⟨le_rfl,by simpa using start,B.2.2.2.2.2.2.2.2.1 R (by omega) le_rfl,
        B.2.2.2.2.2.2.2.2.2⟩⟩
  | succ m ih =>
    let w := v*2^m
    have eq : v*2^(m+1) = 2*w := by unfold w; rw [pow_succ]; ring
    rw [eq] at big
    obtain ⟨p,l,r,f,C,old⟩ := ih (by change 2*w ≤ D; omega)
    have size : 3*2^(m+1)+2 ≤ 2*w := by
      have t := Nat.mul_le_mul_right (2^m) B.1
      have t' : 0 < 2^m := Nat.pow_pos (by decide)
      unfold w
      rw [pow_succ]
      omega
    obtain ⟨g,lift⟩ := multiply_rises C (by change 2*w ≤ D; omega)
      (Nat.pow_pos (by decide)) size f old
    rw [eq, triangle, pow_add]
    exact ⟨l,2*w*l+2,2*w*(r+1),g,advance C,lift⟩

/-- Start at height 2^k, take m doublings and obtain at least
2^(m(m+1)/2) different quotient indices witnessing the target. -/
theorem many_crossings (k m : ℕ) (hk : 2 ≤ k) (hs : k+m+1 ≤ k*(k+1)/2) :
    let W := 2^(k+m)
    let N := 2^(m*(m+1)/2)
    ∃ f : ℕ → ℕ, (∀ i j, i < j → j < N → f i < f j) ∧
      ∀ i, i < N → a (f i) = W ∧ a (f i+1) = W+1 ∧
        a (2*W*(f i+1)-1) = 2*W ∧ a (2*W*(f i+1)) = 2*W := by
  obtain ⟨P,L,R,lb,B⟩ := large_band k hk
  have h : 2*(2^k*2^m) ≤ R := by
    rw [← pow_add, Nat.mul_comm 2, ← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) hs).trans lb
  obtain ⟨p,l,r,f,C,strict,w⟩ := tower B m _ le_rfl h
  rw [pow_add]
  refine ⟨f,strict,?_⟩
  intro i hi
  obtain ⟨lo,u,e,g⟩ := w i hi
  have d := (Nat.mul_le_mul_left (2*(2^k*2^m))
    (show f i-r ≤ f i-r+1 by omega)).trans u
  exact ⟨e,g,early_pair C lo d e⟩

end

/-- Does a rise from an even height imply a rise from the next odd height?
The two rises need not be at consecutive indices. -/
def H1 : Prop :=
  ∀ t : ℕ, 2 ≤ t → (∃ j : ℕ, a j = 2*t ∧ a (j+1) = 2*t+1) →
    ∃ i : ℕ, a i = 2*t+1 ∧ a (i+1) = 2*t+1+1

/-- For an interior height admitting a rise, can one choose a rise with
a synchronizing window of length at most twice that height? All sequence
indices read in the window are strictly less than 2*(q+1). -/
def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 2^k < r → r < 2^(k+1) →
    (∃ i : ℕ, a i = r ∧ a (i+1) = r+1) →
    let v := 2^k
    ∃ P L R q : ℕ, (4 ≤ v ∧ 1 ≤ P ∧ P ≤ L ∧ v ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
      (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
      (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1) ∧
      R ≤ q ∧ q < 2*v*(R+1) ∧ a q = r ∧ a (q+1) = r+1 ∧
      let x := 2*r*(q+1)
      ∃ (s : ℕ) (lo hi : ℕ → ℕ), 2*v*L+2 ≤ s ∧ s+3 ≤ x ∧ x ≤ s+2*r ∧
      (∀ j d, s ≤ j → j < x → 2*v ≤ d → d ≤ 4*v →
        (s+2 ≤ j → lo (j-1)+lo (j-2) ≤ d ∧ d ≤ hi (j-1)+hi (j-2)) →
        lo j ≤ a (j/d) ∧ a (j/d) ≤ hi j) ∧
      (∀ j, x ≤ j+3 → j < x → lo j = r ∧ hi j = r)

theorem lifts (odd : H1) (sync : H2) (r : ℕ) (hr : 2 ≤ r) :
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a (2*r*(q+1)-1) = 2*r ∧ a (2*r*(q+1)) = 2*r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases sm : r ≤ 3
    · exact small r hr sm
    let k := Nat.log 2 r
    have low : 2^k ≤ r := Nat.pow_log_le_self 2 (by omega)
    have up : r < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hk : 2 ≤ k := by
      by_contra! h
      have : 2^(k+1) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases low.eq_or_lt with e|e
    · rw [← e]
      exact powers k hk
    let t := r/2
    have ht : 2 ≤ t := by unfold t; omega
    obtain ⟨i,h,h',f,g⟩ := ih t (by unfold t; omega) ht
    have even : ∃ j, a j = 2*t ∧ a (j+1) = 2*t+1 :=
      ⟨_,g,even_rise ht h h' f g⟩
    have rise : ∃ j, a j = r ∧ a (j+1) = r+1 := by
      rcases (show r = 2*t ∨ r = 2*t+1 by unfold t; omega) with u|u
      · rw [u]
        exact even
      · rw [u]
        exact odd t ht even
    obtain ⟨P,L,R,q,B,_,bound,a₀,a₁,cert⟩ := sync k r hk e up rise
    have cap : 2*r*(q+1) ≤ 4*2^k*(2*2^k*(R+1)+1) := by
      rw [pow_succ] at up
      apply Nat.mul_le_mul (by omega) (by omega)
    exact ⟨q,a₀,a₁,force_pair B cap cert⟩

theorem main : H1 → H2 → OMA.R_oeis_a335898_R2.H2 := by
  intro h1 h2 r hr _
  obtain ⟨q,l,u,f,g⟩ := lifts h1 h2 r hr
  have big : 2*r ≤ 2*r*(q+1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨e,w⟩ := boundary (q := q) (show 2 ≤ 2*r by omega)
  refine ⟨2*r*(q+1)-1,2*r,by omega,by omega,f,?_⟩
  rw [Nat.sub_add_cancel (by omega),e,w]
  exact ⟨g,rfl,l,u⟩

end OMA.R_oeis_a335898_R2_H2_R1
