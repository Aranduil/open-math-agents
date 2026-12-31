import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Parent https://github.com/lefttosolve2/open-math-agents/pull/413644
-- The reflected seed n+2-i is from Henry He's reflection argument in
-- https://github.com/lefttosolve2/open-math-agents/pull/393375
-- Compare the first row supported only by seeds 6 mod 8 with E.
-- In that row, every value above 2 forces two different kinds of
-- subtraction along the last path from a different residue class.
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a177356 (rumorSeq)
open OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1 (coincide keep_zero strict next_value)

private theorem tauEven {n w d : Nat} (ew : w%2 = 0) (en : n%2 = 0)
    (ed : d%2 = 0) : rumorSeq 2 n w d % 2 = 0 := by
  cases d with
  | zero => exact ew
  | succ i =>
    have dv : 2 ∣ i+1+n := by omega
    let q := 2 * rumorSeq 2 n w i / (i+1+n)
    have s : rumorSeq 2 n w (i+1) + q*(i+1+n) = 2*rumorSeq 2 n w i := by
      rw [Nat.mul_comm q]; exact Nat.mod_add_div _ _
    obtain ⟨z,hz⟩ := Nat.dvd_mul_left_of_dvd dv q
    omega

private theorem tauMirror (n r : Nat) (hr : r < n) (hu : 2 < r) (k : Nat)
    (live : ∀ i ≤ k, 2 < rumorSeq 2 n r i) :
    rumorSeq 2 n r k + rumorSeq 2 n (n+2-r) k = n+k+2 := by
  have hy : n+2-r < n := by omega
  induction k with
  | zero => simp only [rumorSeq]; omega
  | succ k ih =>
    have e := ih (fun i hi => live i (by omega))
    have h := live (k+1) le_rfl
    rw [next_value hr] at h
    rw [next_value hr, next_value hy]
    split_ifs at h ⊢ <;> omega


private theorem firstClean {n E : Nat} (hn : 40 ≤ n) (en : n%8 = 0)
    (six : ∀ i < n, i%2 = 0 → rumorSeq 2 n i E ≠ 0 → i%8 = 6) :
    ∃ t ≤ E, 2 ≤ t ∧ t%2 = 0 ∧
      (∀ i < n, i%2 = 0 → rumorSeq 2 n i t ≠ 0 → i%8 = 6) ∧
      ∃ b < n, b%2 = 0 ∧ b%8 ≠ 6 ∧ rumorSeq 2 n b t = 0 ∧
        ∀ s < t, rumorSeq 2 n b s ≠ 0 := by
  classical
  let P := fun t => ∀ i < n, i%2 = 0 → rumorSeq 2 n i t ≠ 0 → i%8 = 6
  have ex : ∃ t, P t := ⟨E,six⟩
  let t := Nat.find ex
  have ht : P t := Nat.find_spec ex
  have tp : 0 < t := by
    by_contra! low
    have := ht 2 (by omega) (by decide) (by
      rw [show t = 0 by omega]; exact (by decide : 2 ≠ (0:Nat)))
    omega
  have prev : ¬ P (t-1) := Nat.find_min ex (show t-1 < t by omega)
  unfold P at prev
  push Not at prev
  obtain ⟨b,hb,eb,live,bad⟩ := prev
  have dead : rumorSeq 2 n b t = 0 := by
    by_contra nz
    exact bad (ht b hb eb nz)
  have et : t%2 = 0 := by
    have d := dead
    rw [show t = t-1+1 by omega,next_value hb] at d
    split at d <;> omega
  refine ⟨t,Nat.find_min' ex (show P E from six),by omega,et,ht,b,hb,eb,bad,dead,?_⟩
  intro s lt z
  exact live (keep_zero z (by omega))

-- Without a simultaneous subtraction the third seed n+2-i-b would
-- track the complement of the sum all the way to t and survive.
private theorem together {n t i b : Nat} (en : n%8 = 0)
    (six : ∀ x < n, x%2 = 0 → rumorSeq 2 n x t ≠ 0 → x%8 = 6)
    (hi : i < n) (ei : i%2 = 0) (high : 2 < rumorSeq 2 n i t)
    (hb : b < n) (eb : b%2 = 0) (bad : b%8 ≠ 6)
    (dead : rumorSeq 2 n b t = 0) (last : ∀ s < t, rumorSeq 2 n b s ≠ 0) :
    ∃ s < t, n+s+1 ≤ 2*rumorSeq 2 n b s ∧ n+s+1 ≤ 2*rumorSeq 2 n i s := by
  by_contra! no
  have live : rumorSeq 2 n i t ≠ 0 := by omega
  have above (s : Nat) (le : s ≤ t) : 2 < rumorSeq 2 n i s + rumorSeq 2 n b s := by
    by_cases e : s = t
    · subst s; omega
    have := last s (by omega)
    have nz : rumorSeq 2 n i s ≠ 0 := fun d => live (keep_zero d le)
    have diff : rumorSeq 2 n i s ≠ rumorSeq 2 n b s :=
      fun z => live ((coincide z le).trans dead)
    omega
  have below (s : Nat) (le : s ≤ t) : rumorSeq 2 n i s + rumorSeq 2 n b s < n+s+2 := by
    by_contra! big
    have mono : ∀ d, s ≤ d → d ≤ t →
        n+d+2 ≤ rumorSeq 2 n i d + rumorSeq 2 n b d := by
      intro d sd
      induction d,sd using Nat.le_induction with
      | base => exact fun _ => big
      | succ d sd ih =>
        intro dt
        have := ih (by omega)
        have := no d (by omega)
        rw [next_value hi,next_value hb]
        split_ifs <;> omega
    have := mono t le le_rfl
    have := strict hi t
    omega
  have low : 2 < i+b := above 0 (Nat.zero_le _)
  have up : i+b < n+0+2 := below 0 (Nat.zero_le _)
  let x := n+2-(i+b)
  have hx : x < n := by unfold x; omega
  have sum : i+b+x = n+2 := by unfold x; omega
  have path (s : Nat) (le : s ≤ t) :
      rumorSeq 2 n i s + rumorSeq 2 n b s + rumorSeq 2 n x s = n+s+2 := by
    induction s with
    | zero => exact sum
    | succ s ih =>
      have := ih (by omega)
      have l := above _ le
      have h := below _ le
      rw [next_value hi,next_value hb] at l h
      rw [next_value hi,next_value hb,next_value hx]
      split_ifs at l h ⊢ <;> omega
  have := path t le_rfl
  have := strict hi t
  have := six i hi ei live
  have := six x hx (by omega) (by omega)
  omega

private theorem separate {n t i b : Nat} (_hn : 40 ≤ n) (en : n%8 = 0)
    (six : ∀ x < n, x%2 = 0 → rumorSeq 2 n x t ≠ 0 → x%8 = 6)
    (hi : i < n) (ei : i%2 = 0) (high : 2 < rumorSeq 2 n i t)
    (hb : b < n) (eb : b%2 = 0)
    (dead : rumorSeq 2 n b t = 0) (last : ∀ s < t, rumorSeq 2 n b s ≠ 0) :
    ∃ j < t, rumorSeq 2 n i j = 2 ∧
      ∃ s < t, j ≤ s ∧ n+s+1 ≤ 2*rumorSeq 2 n b s ∧ 2*rumorSeq 2 n i s < n+s+1 := by
  have live : rumorSeq 2 n i t ≠ 0 := by omega
  have hit : ∃ j < t, rumorSeq 2 n i j = 2 := by
    by_contra! no
    have big (s : Nat) (le : s ≤ t) : 2 < rumorSeq 2 n i s := by
      have nz : rumorSeq 2 n i s ≠ 0 := fun d => live (keep_zero d le)
      by_contra! low
      have st : s < t := by
        by_contra! z
        rw [show s = t by omega] at low
        omega
      have := no s st
      have one : rumorSeq 2 n i s = 1 := by omega
      have nxt : rumorSeq 2 n i (s+1) = 2 := by rw [next_value hi,one]; split <;> omega
      by_cases e : s+1 = t
      · rw [e] at nxt; omega
      exact no _ (by omega) nxt
    have u : 2 < i := big 0 (Nat.zero_le _)
    have := tauMirror n i hi u t big
    have := strict hi t
    have := six i hi ei live
    have := six (n+2-i) (by omega) (by omega) (by omega)
    omega
  obtain ⟨j,jt,z⟩ := hit
  refine ⟨j,jt,z,?_⟩
  have ej : j%2 = 0 := by
    by_contra odd
    have := tauEven (n := n) (d := j-1) ei (by omega) (by omega)
    rw [show j = j-1+1 by omega,next_value hi] at z
    split at z <;> omega
  have := tauEven (n := n) (d := j) eb (by omega) ej
  have := last j jt
  by_contra! no
  have mono (s : Nat) (js : j ≤ s) : s ≤ t → rumorSeq 2 n i s ≤ rumorSeq 2 n b s := by
    induction s,js using Nat.le_induction with
    | base => intro; omega
    | succ s js ih =>
      intro le
      have := ih (by omega)
      have := no s (by omega) js
      rw [next_value hi,next_value hb]
      split_ifs <;> omega
  have := mono t jt.le le_rfl
  omega

-- The last loss outside residue 6 occurs at E. No live value is 2.
def H1 : Prop :=
  ∀ a v u k E y : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let n := 4*a
    let M := n+E
    let L := n+2*k
    let z := fun w => rumorSeq 2 n w (2*k)
    u+2 < E → E ≤ 2*k → E%8 = 0 → L%8 = 0 →
    M%32 ≠ 16 → (∀ d ≤ E, 2 ≤ d → d%2 = 0 → ¬ 2^(d+1) ∣ M-d) →
    (∀ d ≤ L, ∀ q ≤ L, d%8 = 0 → L ≠ d+16*2^d+32*2^d*q) →
    (∃ r < n, r%2 = 0 ∧ rumorSeq 2 n r E = 0 ∧
      4*rumorSeq 2 n r (E-2) = M) →
    y < L+2 → y%8 = 6 → z v ≠ 0 →
    (∃ w < n, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ w < n, w%2 = 0 → rumorSeq 2 n w E = 0 ∨
      (v ≤ w ∧ w%8 = 6 ∧ (4*z w = y+(L+2) ∨ 4*z w+2 = y+2*(L+2)))) →
    (∀ w < n, w%2 = 0 → rumorSeq 2 n w E ≠ 2) →
    (∀ w < n, w%2 = 0 → rumorSeq 2 n w (E-2) ≠ 0 →
      ∃ j ≤ E-2, rumorSeq 2 n w j = 2) →
    (∃ j ≤ E-2, j ≠ u+2 ∧ M ≤ 8*2^(E-2-j) ∧
      4*rumorSeq 2 (n+j) 2 (E-2-j) = M) →
    ∀ b < n, b%2 = 0 → b%8 ≠ 6 → rumorSeq 2 n b E = 0 →
    (∀ s < E, rumorSeq 2 n b s ≠ 0) →
    (∀ i < n, i%2 = 0 → rumorSeq 2 n i E ≠ 0 →
      (∃ s < E, n+s+1 ≤ 2*rumorSeq 2 n b s ∧ n+s+1 ≤ 2*rumorSeq 2 n i s) ∧
      (∃ j < E, rumorSeq 2 n i j = 2 ∧
        ∃ s < E, j ≤ s ∧ n+s+1 ≤ 2*rumorSeq 2 n b s ∧ 2*rumorSeq 2 n i s < n+s+1)) →
    ∃ t, rumorSeq 2 (n+(u+2)) 2 t = 0

-- Earlier loss. The three distinct positive values at t include a
-- path dying at E. Only the value 2 can escape the two bit tests.
def H2 : Prop :=
  ∀ a v u k E y : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let n := 4*a
    let M := n+E
    let L := n+2*k
    let z := fun w => rumorSeq 2 n w (2*k)
    u+2 < E → E ≤ 2*k → E%8 = 0 → L%8 = 0 →
    M%32 ≠ 16 → (∀ d ≤ E, 2 ≤ d → d%2 = 0 → ¬ 2^(d+1) ∣ M-d) →
    (∀ d ≤ L, ∀ q ≤ L, d%8 = 0 → L ≠ d+16*2^d+32*2^d*q) →
    (∃ r < n, r%2 = 0 ∧ rumorSeq 2 n r E = 0 ∧
      4*rumorSeq 2 n r (E-2) = M) →
    y < L+2 → y%8 = 6 → z v ≠ 0 →
    (∃ w < n, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ w < n, w%2 = 0 → rumorSeq 2 n w E = 0 ∨
      (v ≤ w ∧ w%8 = 6 ∧ (4*z w = y+(L+2) ∨ 4*z w+2 = y+2*(L+2)))) →
    (∀ w < n, w%2 = 0 → rumorSeq 2 n w E ≠ 2) →
    (∀ w < n, w%2 = 0 → rumorSeq 2 n w (E-2) ≠ 0 →
      ∃ j ≤ E-2, rumorSeq 2 n w j = 2) →
    (∃ j ≤ E-2, j ≠ u+2 ∧ M ≤ 8*2^(E-2-j) ∧
      4*rumorSeq 2 (n+j) 2 (E-2-j) = M) →
    ∀ t b, 2 ≤ t → t+2 ≤ E → t%2 = 0 → b < n → b%2 = 0 → b%8 ≠ 6 →
    rumorSeq 2 n b t = 0 → (∀ s < t, rumorSeq 2 n b s ≠ 0) →
    (∀ i < n, i%2 = 0 → rumorSeq 2 n i t ≠ 0 → i%8 = 6) →
    (∃ w < n, ∃ r < n, w%2 = 0 ∧ r%2 = 0 ∧
      v%8 = 6 ∧ w%8 = 6 ∧ r%8 = 6 ∧
      rumorSeq 2 n v t ≠ 0 ∧ rumorSeq 2 n w t ≠ 0 ∧ rumorSeq 2 n r t ≠ 0 ∧
      rumorSeq 2 n v t ≠ rumorSeq 2 n w t ∧ rumorSeq 2 n v t ≠ rumorSeq 2 n r t ∧
      rumorSeq 2 n w t ≠ rumorSeq 2 n r t ∧ rumorSeq 2 n r E = 0 ∧
      4*rumorSeq 2 n r (E-2) = M ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ i < n, i%2 = 0 → rumorSeq 2 n i t ≠ 0 → rumorSeq 2 n i t ≠ 2 →
      (∃ s < t, n+s+1 ≤ 2*rumorSeq 2 n b s ∧ n+s+1 ≤ 2*rumorSeq 2 n i s) ∧
      (∃ j < t, rumorSeq 2 n i j = 2 ∧
        ∃ s < t, j ≤ s ∧ n+s+1 ≤ 2*rumorSeq 2 n b s ∧ 2*rumorSeq 2 n i s < n+s+1)) →
    ∃ t, rumorSeq 2 (n+(u+2)) 2 t = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro late early a v u k E y ha ea hv ev band hu eu pre eq n M L z before le ee el res holes gap
    death hy ey nv pair cover none sweep launch
  have hn : 40 ≤ n := by unfold n; omega
  have en : n%8 = 0 := by unfold n; omega
  have six (i : Nat) (hi : i < n) (ei : i%2 = 0) (nz : rumorSeq 2 n i E ≠ 0) :
      i%8 = 6 := ((cover i hi ei).resolve_left nz).2.1
  obtain ⟨t,te,tp,et,clean,b,hb,eb,bad,d,last⟩ := firstClean hn en six
  have mix : (∀ i < n, i%2 = 0 → rumorSeq 2 n i t ≠ 0 → rumorSeq 2 n i t ≠ 2 →
      (∃ s < t, n+s+1 ≤ 2*rumorSeq 2 n b s ∧ n+s+1 ≤ 2*rumorSeq 2 n i s) ∧
      (∃ j < t, rumorSeq 2 n i j = 2 ∧
        ∃ s < t, j ≤ s ∧ n+s+1 ≤ 2*rumorSeq 2 n b s ∧ 2*rumorSeq 2 n i s < n+s+1)) := by
    intro i hi ei live ne
    have := tauEven (n := n) (d := t) ei (by omega) et
    have high : 2 < rumorSeq 2 n i t := by omega
    exact ⟨together en clean hi ei high hb eb bad d last,
      separate hn en clean hi ei high hb eb d last⟩
  by_cases equal : t = E
  · subst t
    exact late a v u k E y ha ea hv ev band hu eu pre eq before le ee el res holes gap
      death hy ey nv pair cover none sweep launch b hb eb bad d last
      (fun i hi ei live => mix i hi ei live (none i hi ei))
  have lim : t+2 ≤ E := by omega
  refine early a v u k E y ha ea hv ev band hu eu pre eq before le ee el res holes gap
      death hy ey nv pair cover none sweep launch
    t b tp lim et hb eb bad d last clean ?_ mix
  obtain ⟨w,hw,ew,nw,ne⟩ := pair
  obtain ⟨r,hr,er,die,q⟩ := death
  have vt : rumorSeq 2 n v t ≠ 0 := fun x => nv (keep_zero x (by omega))
  have wt : rumorSeq 2 n w t ≠ 0 := fun x => nw (keep_zero x (by omega))
  have rt : rumorSeq 2 n r t ≠ 0 := by
    intro x
    have := keep_zero x (show t ≤ E-2 by omega)
    unfold M at q
    omega
  have sep (i : Nat) (nz : z i ≠ 0) : rumorSeq 2 n i t ≠ rumorSeq 2 n r t := by
    intro same
    exact nz (keep_zero ((coincide same te).trans die) le)
  exact ⟨w,hw,r,hr,ew,er,ev,clean w hw ew wt,clean r hr er rt,vt,wt,rt,
    fun same => ne (coincide same.symm (by omega)),sep v nv,sep w nw,die,q,nw,ne⟩

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
