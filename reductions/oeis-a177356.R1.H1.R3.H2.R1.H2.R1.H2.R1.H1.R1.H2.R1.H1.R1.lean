import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Parent https://github.com/lefttosolve2/open-math-agents/pull/412194
-- The reflection argument uses Henry He's reflected
-- https://github.com/lefttosolve2/open-math-agents/pull/393375
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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

private theorem mirror (n r : Nat) (hr : r < n) (hu : 2 < r) (k : Nat)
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

-- For a layer D divisible by 2^(i+1), no state i steps later
-- lies strictly between a multiple of 2^(i+1) and that multiple + i + 2.
private theorem hole {n w s i : Nat} (hw : w < n)
    (ev : rumorSeq 2 n w s % 2 = 0) (dv : 2^(i+1) ∣ n+s)
    (c : Nat) (hc : 2^(i+1) ∣ c) :
    rumorSeq 2 n w (s+i) ≤ c ∨ c+i+2 ≤ rumorSeq 2 n w (s+i) := by
  induction i generalizing c with
  | zero =>
    have ec : c%2 = 0 := Nat.mod_eq_zero_of_dvd hc
    have ne : rumorSeq 2 n w s ≠ c+1 := by
      intro h
      rw [h,Nat.add_mod,ec] at ev
      contradiction
    rw [Nat.add_zero,Nat.add_zero]
    omega
  | succ i ih =>
    have step (a : Nat) (ha : 2^(i+1+1) ∣ a) :
        2*rumorSeq 2 n w (s+i) ≤ a ∨ a+2*i+4 ≤ 2*rumorSeq 2 n w (s+i) := by
      obtain ⟨q,rfl⟩ := ha
      have old := dvd_trans (pow_dvd_pow (2:Nat) (show i+1 ≤ i+1+1 by omega)) dv
      have h := ih old (2^(i+1)*q) (dvd_mul_right _ _)
      rw [pow_succ' 2 (i+1),Nat.mul_assoc]
      omega
    rw [← Nat.add_assoc s i 1,next_value hw]
    split
    · have := step c hc
      omega
    have := step (c+(n+s)) (Nat.dvd_add hc dv)
    omega

private theorem death_hole {n w E : Nat} (en : n%2 = 0)
    (hw : w < n) (ew : w%2 = 0) (q : 4*rumorSeq 2 n w (E-2) = n+E) :
    ∀ d ≤ E, 2 ≤ d → d%2 = 0 → ¬ 2^(d+1) ∣ n+E-d := by
  intro d hd lo ed dv
  let i := d-2
  let s := E-d
  have evenE : E%2 = 0 := by omega
  have eq : n+E-d = n+s := by omega
  rw [eq] at dv
  have dv' : 2^(i+1) ∣ n+s :=
    dvd_trans (pow_dvd_pow (2:Nat) (show i+1 ≤ d+1 by omega)) dv
  obtain ⟨j,hj⟩ := dv
  rw [show d+1 = i+1+2 by omega,pow_add,show (2:Nat)^2 = 4 by decide] at hj
  rw [show 2^(i+1)*4*j = 4*(2^(i+1)*j) by ring] at hj
  have h := hole (s := s) hw (evenState ew en (by omega)) dv'
    (2^(i+1)*j) (dvd_mul_right _ _)
  rw [show s+i = E-2 by omega] at h
  omega

private theorem quarter_residue {n w E : Nat} (hn : 40 ≤ n) (en : n%8 = 0)
    (hw : w < n) (ew : w%2 = 0) (he : 8 ≤ E) (ee : E%8 = 0)
    (q : 4*rumorSeq 2 n w (E-2) = n+E) : (n+E)%32 ≠ 16 := by
  let j := (E-4)/2
  have h := code n w j (by omega) (by omega) hw ew
  dsimp only at h
  rw [show 2*(j+1) = E-2 by omega,show n+2*j+2 = n+E-2 by omega] at h
  obtain ⟨e,h|h|h|h⟩ := h <;> omega

private theorem growth (m i : Nat) : rumorSeq 2 m 2 i ≤ 2*2^i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [rumorSeq,pow_succ]
    exact (Nat.mod_le _ _).trans (by omega)

-- A reflected pair still above the boundary at E-2 cannot persist
-- through E. If one member dies, the other reaches two.
private theorem reflect_end {n r E : Nat} (hn : 40 ≤ n) (he : 8 ≤ E)
    (hr : r < n) (hu : 2 < r) (h : 4*rumorSeq 2 n r (E-2) = n+E)
    (e : rumorSeq 2 n r (E-2) + rumorSeq 2 n (n+2-r) (E-2) = n+E) :
    rumorSeq 2 n (n+2-r) E = 2 := by
  have hs : n+2-r < n := by omega
  rw [show E = E-2+1+1 by omega]
  rw [next_value hs (E-2+1),next_value hs (E-2)]
  split_ifs <;> omega

private theorem swept {n E : Nat} (hn : 40 ≤ n) (en : n%8 = 0)
    (he : 8 ≤ E) (ee : E%8 = 0)
    (six : ∀ w < n, w%2 = 0 → rumorSeq 2 n w E ≠ 0 → w%8 = 6)
    (none : ∀ w < n, w%2 = 0 → rumorSeq 2 n w E ≠ 2) :
    ∀ w < n, w%2 = 0 → rumorSeq 2 n w (E-2) ≠ 0 →
      ∃ j ≤ E-2, rumorSeq 2 n w j = 2 := by
  intro w hw ew nz
  by_contra no
  have big (i : Nat) (hi : i ≤ E-2) : 2 < rumorSeq 2 n w i := by
    have a : rumorSeq 2 n w i ≠ 0 := fun z => nz (keep_zero z hi)
    have b : rumorSeq 2 n w i ≠ 2 := fun z => no ⟨i,hi,z⟩
    by_contra! small
    have one : rumorSeq 2 n w i = 1 := by omega
    have lt : i < E-2 := by
      by_contra! r
      have := evenState (d := i) ew (by omega : n%2 = 0) (by omega)
      omega
    apply no
    refine ⟨i+1,lt,?_⟩
    rw [next_value hw,one]
    split <;> omega
  have hu : 2 < w := big 0 (by omega)
  have eq := mirror n w hw hu (E-2) big
  rw [show n+(E-2)+2 = n+E by omega] at eq
  let r := n+2-w
  have hr : r < n := by omega
  have er : r%2 = 0 := by omega
  have quarter (a : Nat) (ha : a < n) (ea : a%2 = 0)
      (pos : 2 < rumorSeq 2 n a (E-2)) (d : rumorSeq 2 n a E = 0) :
      4*rumorSeq 2 n a (E-2) = n+E := by
    let j := (E-2)/2
    have h := code n a j (by omega) (by omega) ha ea
    dsimp only at h
    rw [show 2*(j+1) = E by omega,d,show 2*j = E-2 by omega,
      show n+(E-2)+2 = n+E by omega] at h
    obtain ⟨e,h|h|h|h⟩ := h <;> omega
  by_cases z : rumorSeq 2 n w E = 0
  · exact none r hr er (reflect_end hn he hw hu (quarter w hw ew (big _ le_rfl) z) eq)
  have a := six w hw ew z
  have d : rumorSeq 2 n r E = 0 := by
    by_contra p
    have := six r hr er p
    omega
  have bound := strict hw (E-2)
  change rumorSeq 2 n w (E-2) + rumorSeq 2 n r (E-2) = n+E at eq
  have q := quarter r hr er (by omega) d
  have h := reflect_end hn he hr (by omega) q
  rw [show n+2-r = w by omega] at h
  exact none w hw ew (h (by omega))

private theorem hit {n v u : Nat} (hv : v < n) (hn : 40 ≤ n)
    (e : 4*rumorSeq 2 n v u = n+u+4) : rumorSeq 2 n v (u+2) = 2 := by
  rw [next_value hv (u+1),next_value hv u]
  split_ifs <;> omega

private theorem permanent {n w i : Nat} (live : ∀ t, rumorSeq 2 n w t ≠ 0)
    (h : rumorSeq 2 n w i = 2) : ¬ ∃ t, rumorSeq 2 (n+i) 2 t = 0 := by
  rintro ⟨t,e⟩
  apply live (i+t)
  rw [advance,h,e]

private theorem collision {m x b y : Nat} (em : m%8 = 2)
    (h : x%2 = 0 ∧ (4*x = y ∨ 4*x = y+m ∨ 4*x+2 = y+2*m ∨ 4*x+2 = y+3*m))
    (g : b%2 = 0 ∧ (4*b = y ∨ 4*b = y+m ∨ 4*b+2 = y+2*m ∨ 4*b+2 = y+3*m))
    (ne : x ≠ b) : y%8 = 6 := by
  obtain ⟨ex,h|h|h|h⟩ := h <;> obtain ⟨eb,g|g|g|g⟩ := g <;> omega

-- All tests before the stopping conclusion now use finite prefixes.
-- At L the two allowed positive values differ by L/4.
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
    (∃ w < n, w%2 = 0 ∧ rumorSeq 2 n w E = 2) →
    L+2 < 8*2^(2*k-E) →
    ∃ t, rumorSeq 2 M 2 t = 0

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
    ∃ t, rumorSeq 2 (n+(u+2)) 2 t = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a v u k E ha ea hv ev band hu eu pre eq n live stable meet
    fv origin _ el apart merged free _ st _ em death
  by_contra! early
  have le : E ≤ 2*k := by omega
  have en : n%8 = 0 := by omega
  have ee : E%8 = 0 := by omega
  have six (w : Nat) (hw : w < n) (ew : w%2 = 0) (p : rumorSeq 2 n w E ≠ 0) :
      w%8 = 6 := (origin w hw ew (st w hw ew p)).2
  have before : u+2 < E := by
    by_contra! late
    have z : rumorSeq 2 n (n+2-v) E = 0 := by
      by_contra nz
      have := six (n+2-v) (by omega) (by omega) nz
      omega
    have m := mirror n v hv (by omega) E (fun i hi => pre i (by omega))
    have b : rumorSeq 2 n v E < n+E+2 :=
      lt_trans (strict (n := n) hv E) (by omega)
    rw [z,Nat.add_zero] at m
    exact (ne_of_lt b) m
  have he : 8 ≤ E := by omega
  obtain ⟨r,hr,er,dead,q⟩ := death
  have mod32 := quarter_residue (by omega) en hr er he ee q
  have holes := death_hole (by omega) hr er q
  let L := n+2*k
  let y := rumorSeq 2 n v (2*(k+1))
  let z := fun w => rumorSeq 2 n w (2*k)
  have limit : y < L+2 := by have := strict hv (2*(k+1)); omega
  have edge (w : Nat) (hw : w < n) (ew : w%2 = 0) (f : live w) :
      z w%2 = 0 ∧ (4*z w = y ∨ 4*z w = y+(L+2) ∨
      4*z w+2 = y+2*(L+2) ∨ 4*z w+2 = y+3*(L+2)) := by
    have g := merged w hw ew f
    rw [show 2*k+2 = 2*(k+1) by omega] at g
    unfold y
    rw [← g]
    exact code n w k (by omega) (by omega) hw ew
  unfold meet at apart
  push Not at apart
  obtain ⟨p,hp,ep,fp,diff⟩ := apart
  have ey := collision (by omega) (edge p hp ep fp) (edge v hv (by omega) fv) diff
  have cover (w : Nat) (hw : w < n) (ew : w%2 = 0) :
      rumorSeq 2 n w E = 0 ∨
      (v ≤ w ∧ w%8 = 6 ∧ (4*z w = y+(L+2) ∨ 4*z w+2 = y+2*(L+2))) := by
    by_cases zz : rumorSeq 2 n w E = 0
    · exact Or.inl zz
    have f := st w hw ew zz
    obtain ⟨l,b⟩ := origin w hw ew f
    refine Or.inr ⟨l,b,?_⟩
    obtain ⟨_,g|g|g|g⟩ := edge w hw ew f <;> omega
  have first := h1 a v u k E y ha ea hv ev band hu eu pre eq before le ee el mod32 holes
    (fun d _ t _ => free d t) ⟨r,hr,er,dead,q⟩ limit ey (fv _)
    ⟨p,hp,ep,fp _,diff⟩ cover
  have second := h2 a v u k E y ha ea hv ev band hu eu pre eq before le ee el mod32 holes
    (fun d _ t _ => free d t) ⟨r,hr,er,dead,q⟩ limit ey (fv _)
    ⟨p,hp,ep,fp _,diff⟩ cover
  by_cases two : ∃ w < n, w%2 = 0 ∧ rumorSeq 2 n w E = 2
  · obtain ⟨w,hw,ew,t⟩ := two
    have nz : rumorSeq 2 n w E ≠ 0 := by omega
    have shape := ((cover w hw ew).resolve_left nz).2.2
    have b : z w ≤ 2*2^(2*k-E) := by
      unfold z
      rw [show 2*k = E+(2*k-E) by omega,advance,t,Nat.add_sub_cancel_left]
      exact growth _ _
    exact permanent (st w hw ew nz) t (first ⟨w,hw,ew,t⟩ (by omega))
  push Not at two
  have all := swept (by omega) en he ee six two
  obtain ⟨j,hj,h⟩ := all r hr er (by omega)
  have got : rumorSeq 2 n v (u+2) = 2 := hit hv (by omega) eq
  have ne : j ≠ u+2 := by
    intro e
    rw [e] at h
    exact fv E ((coincide (got.trans h.symm) (by omega)).trans dead)
  have terminal : 4*rumorSeq 2 (n+j) 2 (E-2-j) = n+E := by
    rw [show E-2 = j+(E-2-j) by omega,advance,h] at q
    exact q
  have b := growth (n+j) (E-2-j)
  exact permanent fv got (second two all ⟨j,hj,ne,by omega,terminal⟩)

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
