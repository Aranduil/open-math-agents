import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1

-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/409892
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a177356 (rumorSeq)
open OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1 (advance coincide keep_zero strict next_value)

private theorem code (n w k : Nat) (_hn : 38 ≤ n) (en : n%2 = 0)
    (hw : w < n) (ew : w%2 = 0) :
    let N := n+2*k+2
    let x := rumorSeq 2 n w (2*k)
    let y := rumorSeq 2 n w (2*(k+1))
    x%2 = 0 ∧ (4*x = y ∨ 4*x = y+N ∨
      4*x + 2 = y+2*N ∨ 4*x + 2 = y+3*N) := by
  have state : rumorSeq 2 n w (2*k) < n+2*k ∧ rumorSeq 2 n w (2*k)%2 = 0 := by
    generalize he : 2*k = t
    cases t with
    | zero => exact ⟨by simpa [rumorSeq] using hw, ew⟩
    | succ i =>
      constructor
      · rw [Nat.add_comm n (i+1)]; exact Nat.mod_lt _ (by omega)
      · have d : 2 ∣ i+1+n := by omega
        let q := 2 * rumorSeq 2 n w i / (i+1+n)
        have s : rumorSeq 2 n w (i+1) + q*(i+1+n) = 2*rumorSeq 2 n w i := by
          rw [Nat.mul_comm q]; exact Nat.mod_add_div _ _
        obtain ⟨z,hz⟩ := Nat.dvd_mul_left_of_dvd d q
        omega
  dsimp only
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  refine ⟨state.2, ?_⟩
  let x := rumorSeq 2 n w (2*k)
  let m := 2*k+1+n
  have bounds : x < n+2*k := state.1
  have out : rumorSeq 2 n w (2*k+1+1) = 2*(2*x%m)%(2*k+1+1+n) := rfl
  rw [out]
  have step : 2*x = 2*x%m ∨ 2*x = 2*x%m + m := by
    by_cases h : 2*x < m
    · left; rw [Nat.mod_eq_of_lt h]
    right
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ 2*x), Nat.mod_eq_of_lt (by omega)]
    omega
  have b := Nat.mod_lt (2*x) (show 0 < m by omega)
  by_cases l : 2*(2*x%m) < 2*k+1+1+n
  · rw [Nat.mod_eq_of_lt l]
    omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt l), Nat.mod_eq_of_lt (by omega)]
  omega


private theorem output {m x y z : Nat} (em : m%8 = 2) (ey : y%8 = 6) (hm : 40 ≤ m) (hy : y < m) (hz : z < m)
    (h : x%2 = 0 ∧ (4*x = z ∨ 4*x = z+m ∨ 4*x+2 = z+2*m ∨ 4*x+2 = z+3*m)) (f : 4*x = y+m ∨ 4*x+2 = y+2*m) : z = y := by
  obtain ⟨_,h|h|h|h⟩ := h <;> rcases f with f|f <;> omega

-- After d steps from D divisible by 8*2^d, states are confined to
-- short intervals around multiples of 8*2^d. Their differences omit L/4.
private theorem spread {a b m : Nat} (l : m ∣ a) (r : m ∣ b) (h : a < b) :
    a+m ≤ b := by
  have := Nat.le_of_dvd (show 0 < b-a by omega) (Nat.dvd_sub r l)
  omega

private theorem strip_step {D d x y : Nat} (h : (∃ c : Nat, 8*2^d ∣ c ∧ c+d+2 ≤ x+2*2^d ∧ x ≤ c+2*2^d)) (dv : 8*2^(d+1) ∣ D)
    (e : y = 2*x ∨ y+(D+d+1) = 2*x) : (∃ c : Nat, 8*2^(d+1) ∣ c ∧ c+(d+1)+2 ≤ y+2*2^(d+1) ∧ y ≤ c+2*2^(d+1)) := by
  obtain ⟨c,hc,l,r⟩ := h
  have hc' : 8*2^(d+1) ∣ 2*c := by
    rw [pow_succ',← Nat.mul_assoc,show (8:Nat)*2=2*8 by decide,Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left 2 hc
  rcases e with e|e
  · refine ⟨2*c,hc',?_⟩
    rw [pow_succ]
    omega
  have le : D ≤ 2*c := by
    by_contra! bad
    have := spread hc' dv bad
    rw [pow_succ] at this
    omega
  refine ⟨2*c-D,Nat.dvd_sub hc' dv,?_⟩
  rw [pow_succ]
  omega

theorem spacing_strip {n w b d : Nat} (hn : 40 ≤ n) (en : n%2 = 0)
    (hw : w < n) (ew : w%2 = 0) (hb : 2 ≤ b) (eb : b%2 = 0)
    (dv : 8*2^d ∣ n+b) : (∃ c : Nat, 8*2^d ∣ c ∧ c+d+2 ≤ rumorSeq 2 n w (b+d)+2*2^d ∧ rumorSeq 2 n w (b+d) ≤ c+2*2^d) := by
  induction d with
  | zero =>
    have h8 : (n+b)%8 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using dv)
    let k := (b-2)/2
    have e : b = 2*(k+1) := by omega
    have h := code n w k (by omega) en hw ew
    dsimp only at h
    rw [← e] at h
    let z := rumorSeq 2 n w b
    have p : z%8 = 0 ∨ z%8 = 2 := by
      obtain ⟨ev,f|f|f|f⟩ := h <;> omega
    refine ⟨8*(z/8),by simp,?_⟩
    change 8*(z/8)+0+2 ≤ z+2*2^0 ∧ z ≤ 8*(z/8)+2*2^0
    omega
  | succ i ih =>
    have old : 8*2^i ∣ n+b := by
      rw [pow_succ,← Nat.mul_assoc] at dv
      exact dvd_trans (dvd_mul_right _ _) dv
    apply strip_step (ih old) dv
    rw [← Nat.add_assoc b i 1,next_value hw]
    split <;> omega

-- A multiple of 8A cannot lie strictly between two consecutive ones.
private theorem strip_gap {d x y q : Nat} (hx : (∃ c : Nat, 8*2^d ∣ c ∧ c+d+2 ≤ x+2*2^d ∧ x ≤ c+2*2^d)) (hy : (∃ c : Nat, 8*2^d ∣ c ∧ c+d+2 ≤ y+2*2^d ∧ y ≤ c+2*2^d))
    (h : 4*y = 4*x + (d+16*2^d+32*2^d*q)) : False := by
  obtain ⟨a,ha,la,ua⟩ := hx
  obtain ⟨b,hb,lb,ub⟩ := hy
  have p : 8*2^d ∣ a+8*2^d*q := Nat.dvd_add ha (dvd_mul_right _ _)
  have e : 32*2^d*q = 4*(8*2^d*q) := by ring
  have l : a+8*2^d*q < b := by omega
  have := spread p hb l
  omega

private theorem small_seed {n i : Nat} (hn : 40 ≤ n) (h : 2*2^i < n) :
    rumorSeq 2 n 2 i = 2*2^i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ] at h
    rw [next_value (show 2 < n by omega),ih (by omega),pow_succ]
    split <;> omega

private theorem evenState {n w d : Nat} (ew : w%2 = 0) (en : n%2 = 0)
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

-- A permanent seed in any earlier even row would enter n through
-- n-2, hence through a seed congruent to 0 or 2 modulo eight.
private theorem earliest {n : Nat} (hn : 40 ≤ n) (en : n%8 = 0)
    (six : ∀ w < n, w%2 = 0 → (∀ i, rumorSeq 2 n w i ≠ 0) → w%8 = 6) :
    ∀ p < n, p%2 = 0 → ∀ w < p, w%2 = 0 → ∃ i, rumorSeq 2 p w i = 0 := by
  intro p hp ep w hw ew
  let t := n-2-p
  let r := rumorSeq 2 p w t
  have hr : r < n-2 := by have := strict hw t; omega
  have er : r%2 = 0 := evenState ew ep (by omega)
  have h := code (n-2) r 0 (by omega) (by omega) hr er
  dsimp only at h
  have b : rumorSeq 2 (n-2) r 2 < n := by have := strict hr 2; omega
  by_contra never
  have f : ∀ i, rumorSeq 2 n (rumorSeq 2 (n-2) r 2) i ≠ 0 := by
    intro i z
    apply never
    refine ⟨t+(2+i),?_⟩
    rw [advance,show p+t = n-2 by omega,advance,show n-2+2 = n by omega]
    exact z
  have bad := six _ b (evenState er (by omega) (by decide)) f
  have exclude (x y : Nat) (hy : y%8 = 6)
      (edge : x%2 = 0 ∧ (4*x = y ∨ 4*x = y+n ∨ 4*x+2 = y+2*n ∨ 4*x+2 = y+3*n)) :
      False := by
    have res : y%8 = 0 ∨ y%8 = 2 := by
      obtain ⟨e,g|g|g|g⟩ := edge <;> omega
    omega
  rw [show n-2+2*0+2 = n by omega] at h
  exact exclude (rumorSeq 2 (n-2) r 0) _ bad h

-- E is the first even time when all finite orbits have died.
-- The two terminal preimages at E-2 have different equations.
def H1 : Prop :=
  ∀ a v u k E : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let n := 4*a
    let live := fun w => ∀ i, rumorSeq 2 n w i ≠ 0
    let stable := fun t => ∀ w < n, w%2 = 0 → rumorSeq 2 n w t ≠ 0 → live w
    let meet := fun t => ∀ w < n, w%2 = 0 → live w →
      rumorSeq 2 n w t = rumorSeq 2 n v t
    live v → (∀ w < n, w%2 = 0 → live w → v ≤ w ∧ w%8 = 6) →
    (∀ p < n, p%2 = 0 → ∀ w < p, w%2 = 0 → ∃ i, rumorSeq 2 p w i = 0) →
    (n+2*k)%8 = 0 → ¬ meet (2*k) → meet (2*k+2) →
    (∀ d q : Nat, d%8 = 0 → n+2*k ≠ d+16*2^d+32*2^d*q) →
    E%2 = 0 → stable E → (∀ s < E, s%2 = 0 → ¬ stable s) →
    (n+E)%8 = 0 →
    (∃ w < n, w%2 = 0 ∧ rumorSeq 2 n w E = 0 ∧
      4*rumorSeq 2 n w (E-2) = n+E) →
    2*k+2 < E

def H2 : Prop :=
  ∀ a v u k E : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let n := 4*a
    let live := fun w => ∀ i, rumorSeq 2 n w i ≠ 0
    let stable := fun t => ∀ w < n, w%2 = 0 → rumorSeq 2 n w t ≠ 0 → live w
    let meet := fun t => ∀ w < n, w%2 = 0 → live w →
      rumorSeq 2 n w t = rumorSeq 2 n v t
    live v → (∀ w < n, w%2 = 0 → live w → v ≤ w ∧ w%8 = 6) →
    (∀ p < n, p%2 = 0 → ∀ w < p, w%2 = 0 → ∃ i, rumorSeq 2 p w i = 0) →
    (n+2*k)%8 = 0 → ¬ meet (2*k) → meet (2*k+2) →
    (∀ d q : Nat, d%8 = 0 → n+2*k ≠ d+16*2^d+32*2^d*q) →
    E%2 = 0 → stable E → (∀ s < E, s%2 = 0 → ¬ stable s) →
    (n+E)%8 = 6 →
    (∃ w < n, w%2 = 0 ∧ rumorSeq 2 n w E = 0 ∧
      4*rumorSeq 2 n w (E-2)+2 = 3*(n+E)) →
    2*k+2 < E

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro low high a v u k ha ea hv ev band hu eu pre eq N z y en ey wit shape
  by_contra never
  let n := 4*a
  let live := fun w => ∀ i, rumorSeq 2 n w i ≠ 0
  let stable := fun t => ∀ w < n, w%2 = 0 → rumorSeq 2 n w t ≠ 0 → live w
  let meet := fun t => ∀ w < n, w%2 = 0 → live w →
    rumorSeq 2 n w t = rumorSeq 2 n v t
  have fv : live v := by
    intro i dead
    apply never
    refine ⟨i,?_⟩
    have g := keep_zero dead (show i ≤ 2*(k+1)+i by omega)
    rw [advance,show n+2*(k+1) = N by omega] at g
    exact g
  have same (w : Nat) (hw : w < n) (ew : w%2 = 0) (nz : z w ≠ 0) :
      rumorSeq 2 n w (2*(k+1)) = y := by
    have hy : y < N := by have := strict hv (2*(k+1)); omega
    have hz := strict hw (2*(k+1))
    exact output en ey (by omega) hy (by omega) (code n w k (by omega) (by omega) hw ew)
      ((shape w hw ew).resolve_left nz).2.2
  have done : stable (2*k) := by
    intro w hw ew nz i dead
    have g : rumorSeq 2 n w (2*(k+1)) = rumorSeq 2 n v (2*(k+1)) := same w hw ew nz
    exact fv (2*(k+1)+i) ((coincide g (by omega)).symm.trans (keep_zero dead (by omega)))
  have origin (w : Nat) (hw : w < n) (ew : w%2 = 0) (f : live w) :
      v ≤ w ∧ w%8 = 6 := by
    obtain ⟨l,r,_⟩ := (shape w hw ew).resolve_left (f _)
    exact ⟨l,r⟩
  have old := earliest (n := n) (by omega) (by omega) (fun w h e f => (origin w h e f).2)
  have merged : meet (2*k+2) := by
    rw [show 2*k+2 = 2*(k+1) by omega]
    exact fun i h e f => same i h e (f _)
  obtain ⟨w,hw,ew,nw,ne⟩ := wit
  have apart : ¬ meet (2*k) := fun g => ne (g w hw ew (done w hw ew nw))
  have free : ∀ d q : Nat, d%8 = 0 → n+2*k ≠ d+16*2^d+32*2^d*q := by
    intro d q ed h
    have hd : d+2 ≤ 2*k := by
      by_contra! short
      have power : 2^(2*k) ≤ (2:Nat)^d := Nat.pow_le_pow_right (by decide) (by omega)
      have size : 2*2^(2*k) < n := by omega
      have start := small_seed (by omega) size
      have seed : z 2 = 2*2^(2*k) := start
      have pos : 0 < (2:Nat)^(2*k) := by positivity
      rcases shape 2 (by omega) (by decide) with zero|⟨_,r,_⟩ <;> omega
    let b := 2*k-d
    have e : b+d = 2*k := by omega
    have dv : 8*2^d ∣ n+b := by
      refine ⟨2+4*q,?_⟩
      rw [show n+b = 16*2^d+32*2^d*q by omega]
      ring
    have sw := spacing_strip (by omega) (by omega) hw ew (by omega) (by omega) dv
    have sv := spacing_strip (by omega) (by omega) hv (by omega) (by omega) (by omega) dv
    rw [e] at sw sv
    have pw := ((shape w hw ew).resolve_left nw).2.2
    have pv := ((shape v hv (by omega)).resolve_left (fv _)).2.2
    have gap : 4*z w = 4*z v + (d+16*2^d+32*2^d*q) ∨
        4*z v = 4*z w + (d+16*2^d+32*2^d*q) := by omega
    rcases gap with g|g
    · exact strip_gap sv sw g
    exact strip_gap sw sv g
  have existsE : ∃ t, t%2 = 0 ∧ stable t := ⟨2*k,by omega,done⟩
  obtain ⟨E,⟨even,st⟩,minimal⟩ := Nat.findX existsE
  have first (s : Nat) (hs : s < E) (es : s%2 = 0) : ¬ stable s :=
    fun h => minimal s hs ⟨es,h⟩
  have bound : E ≤ 2*k := le_of_not_gt (fun g => first _ g (by omega) done)
  have pos : 0 < E := by
    by_contra! h
    have nz : rumorSeq 2 n 2 E ≠ 0 := by rw [show E = 0 by omega]; exact (by decide : (2:Nat) ≠ 0)
    have := (origin 2 (by omega) (by decide) (st 2 (by omega) (by decide) nz)).2
    omega
  have fail := first (E-2) (by omega) (by omega)
  unfold stable at fail
  push Not at fail
  obtain ⟨r,hr,er,nr,dead⟩ := fail
  have zero : rumorSeq 2 n r E = 0 :=
    Classical.byContradiction (fun nz => dead (st r hr er nz))
  let j := (E-2)/2
  have edge := code n r j (by omega) (by omega) hr er
  dsimp only at edge
  rw [show 2*(j+1) = E by omega,zero,show 2*j = E-2 by omega,
      show n+(E-2)+2 = n+E by omega] at edge
  have gate : ((n+E)%8 = 0 ∧ 4*rumorSeq 2 n r (E-2) = n+E) ∨
      ((n+E)%8 = 6 ∧ 4*rumorSeq 2 n r (E-2)+2 = 3*(n+E)) := by
    obtain ⟨e,h|h|h|h⟩ := edge <;> omega
  have lt : 2*k+2 < E := by
    rcases gate with ⟨m,g⟩|⟨m,g⟩
    · exact low a v u k E ha ea hv ev band hu eu pre eq fv origin old (by omega)
        apart merged free even st first m ⟨r,hr,er,zero,g⟩
    exact high a v u k E ha ea hv ev band hu eu pre eq fv origin old (by omega)
      apart merged free even st first m ⟨r,hr,er,zero,g⟩
  omega

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
