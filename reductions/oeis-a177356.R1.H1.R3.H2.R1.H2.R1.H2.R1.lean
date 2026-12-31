import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1

-- Derived from our FirstTwo argument. The parent reduction is by @HenryHe520.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393375
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a177356 (rumorSeq)
open OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1 (advance coincide keep_zero next_value unit_restart)

private theorem bound (n z t : Nat) (ht : 0 < t) :
    rumorSeq 2 n z t < t+n := by
  cases t with
  | zero => omega
  | succ j => exact Nat.mod_lt _ (by omega)

private theorem step_cases (n z j : Nat) (hj : 0 < j) :
    2 * rumorSeq 2 n z j = rumorSeq 2 n z (j+1) ∨
    2 * rumorSeq 2 n z j = rumorSeq 2 n z (j+1) + (j+1+n) := by
  have h := bound n z j hj
  simp only [rumorSeq]
  by_cases l : 2 * rumorSeq 2 n z j < j+1+n
  · left; rw [Nat.mod_eq_of_lt l]
  right
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt l), Nat.mod_eq_of_lt (by omega :
    2 * rumorSeq 2 n z j - (j+1+n) < j+1+n)]
  omega

theorem firstTwo (n a r j : Nat) (hn : n % 8 = 6) (ha : 4*a = n+2)
    (lo : 2*a ≤ r) (hi : r < 3*a)
    (hj : 0 < j) (he : (n+j)%2 = 0)
    (before : ∀ i < j, 2 < rumorSeq 2 n r i)
    (hit : rumorSeq 2 n r j = 2) :
    8 ≤ j ∧ (j%8 = 0 ∨ j%8 = 2) := by
  have h3 : 3 ≤ j := by
    by_cases bad : 3 ≤ j
    · exact bad
    have e : j = 2 := by omega
    subst j
    have h := before 1 (by decide)
    have t : rumorSeq 2 n r 1 = 2*r-(1+n) := by
      change 2*r%(1+n) = _
      rw [Nat.mod_eq_sub_mod (by omega : 1+n ≤ 2*r), Nat.mod_eq_of_lt (by omega)]
    change 2 * rumorSeq 2 n r 1 % (2+n) = 2 at hit
    rw [Nat.mod_eq_of_lt (by omega : 2 * rumorSeq 2 n r 1 < 2+n)] at hit
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h3
  rw [Nat.add_comm 3 i] at he before hit ⊢
  have d : 2 ∣ i+1+n := by omega
  let q := 2 * rumorSeq 2 n r i / (i+1+n)
  have s : rumorSeq 2 n r (i+1) + q*(i+1+n) = 2*rumorSeq 2 n r i := by
    rw [Nat.mul_comm q]; exact Nat.mod_add_div _ _
  obtain ⟨w,hw⟩ := Nat.dvd_mul_left_of_dvd d q
  have p := step_cases n r (i+1) (by omega)
  have b := step_cases n r (i+1+1) (by omega)
  have h := before (i+1+1) (by omega)
  change rumorSeq 2 n r (i+1+1+1) = 2 at hit
  omega


private theorem highTwo (n a y : Nat) (ha : 4*a = n+2)
    (lo : 2*a ≤ y) (hi : y < 3*a) :
    rumorSeq 2 n y 2 = 4*y - 2*(n+1) := by
  change 2*(2*y%(1+n))%(2+n) = _
  rw [Nat.mod_eq_sub_mod (by omega : 1+n ≤ 2*y),
    Nat.mod_eq_of_lt (by omega : 2*y-(1+n)<1+n),
    Nat.mod_eq_of_lt (by omega : 2*(2*y-(1+n))<2+n)]
  omega

-- Every even state has a representative. If it survives the representative
-- must be an odd member of the upper band and cannot precede r.
private theorem liftEven (n a w : Nat) (ha : 4*a = n+2) (hn : 32 ≤ n)
    (hw : w < 4*a) (he : w%2 = 0) :
    ∃ y < n, y < 3*a ∧ rumorSeq 2 n y 2 = w ∧
      (2*a ≤ y → w = 4*y - 2*(n+1)) := by
  by_cases h : w%4 = 0
  · refine ⟨w/4, by omega, by omega, ?_, by omega⟩
    change 2*(2*(w/4)%(1+n))%(2+n) = _
    rw [Nat.mod_eq_of_lt (by omega : 2*(w/4) < 1+n),
        Nat.mod_eq_of_lt (by omega : 2*(2*(w/4)) < 2+n)]
    omega
  · refine ⟨2*a+w/4, by omega, by omega, ?_, by omega⟩
    rw [highTwo n a _ ha (by omega) (by omega)]
    omega

private theorem collide (a w : Nat) (lo : a < w) (hi : w ≤ 2*a) :
    rumorSeq 2 (4*a) w 2 = rumorSeq 2 (4*a) (w+a) 2 := by
  have h : w < 4*a := by omega
  have g : w+a < 4*a := by omega
  change 2*(2*w%(1+4*a))%(2+4*a) = 2*(2*(w+a)%(1+4*a))%(2+4*a)
  rw [Nat.mod_eq_of_lt (by omega : 2*w < 1+4*a),
      Nat.mod_eq_sub_mod (by omega : 1+4*a ≤ 2*(w+a)),
      Nat.mod_eq_of_lt (by omega : 2*(w+a)-(1+4*a) < 1+4*a)]
  rw [Nat.mod_eq_sub_mod (by omega : 2+4*a ≤ 2*(2*w))]
  congr 1
  omega

-- A two-step shift recovers the even row with no loss of information.
private theorem shift2 (n a y d : Nat) (ha : 4*a = n+2) :
    rumorSeq 2 n y (2+d) = rumorSeq 2 (4*a) (rumorSeq 2 n y 2) d := by
  rw [advance, ha]

private theorem quarter (n r u : Nat) (hu : 4 ≤ u)
    (he : (n+(u+4))%2 = 0)
    (before : ∀ i < u+4, 2 < rumorSeq 2 n r i)
    (hit : rumorSeq 2 n r (u+4) = 2) :
    ((n+u+4)%8=6 ∧ 4*rumorSeq 2 n r (u+2) = n+u+6) ∨
    ((n+u+4)%8=0 ∧ 4*rumorSeq 2 n r (u+2) = 3*(n+u+4)) := by
  have b := before (u+3) (by omega)
  have p := step_cases n r (u+2) (by omega)
  have q := step_cases n r (u+3) (by omega)
  have t := step_cases n r (u+1) (by omega)
  change 2 * rumorSeq 2 n r (u+1) = rumorSeq 2 n r (u+2) ∨ 2 * rumorSeq 2 n r (u+1) = rumorSeq 2 n r (u+2) + (u+2+n) at t
  change 2 * rumorSeq 2 n r (u+2) = rumorSeq 2 n r (u+3) ∨ 2 * rumorSeq 2 n r (u+2) = rumorSeq 2 n r (u+3) + (u+3+n) at p
  change 2 * rumorSeq 2 n r (u+3) = rumorSeq 2 n r (u+4) ∨ 2 * rumorSeq 2 n r (u+3) = rumorSeq 2 n r (u+4) + (u+4+n) at q
  rcases t with t|t <;> rcases p with p|p <;> rcases q with q|q <;> omega

def H1 : Prop :=
  ∀ a v u d : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 → u+2 ≤ d → 4*a ≤ d+4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    rumorSeq 2 (4*a) v d ≠ 0 →
    (∀ w < 4*a, w%2 = 0 → rumorSeq 2 (4*a) w d ≠ 0 →
      v ≤ w ∧ w%8 = 6 ∧ rumorSeq 2 (4*a) w d = rumorSeq 2 (4*a) v d) →
    ∃ t : Nat, rumorSeq 2 (4*a) v t = 0

def H2 : Prop :=
  ∀ a v u d : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 6 → u+2 ≤ d → 4*a ≤ d+4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 3*(4*a+u+2) →
    rumorSeq 2 (4*a) v d ≠ 0 →
    (∀ w < 4*a, w%2 = 0 → rumorSeq 2 (4*a) w d ≠ 0 →
      v ≤ w ∧ w%8 = 6 ∧ rumorSeq 2 (4*a) w d = rumorSeq 2 (4*a) v d) →
    ∃ t : Nat, rumorSeq 2 (4*a) v t = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro left right n a r j h hn h8 ha hr odd lo hi nh hj jh he before hit _ live dead only
  obtain ⟨hj8, hjm⟩ := firstTwo n a r j h8 ha lo hi hj he before hit
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h by omega)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
  rw [Nat.add_comm] at hu
  subst j
  let v := rumorSeq 2 n r 2
  have eq : v = 4*r - 2*(n+1) := highTwo n a r ha lo hi
  have hv : v < 4*a := by omega
  have ev : v%8 = 6 := by omega
  rw [shift2 n a r d ha] at live
  change rumorSeq 2 (4*a) v d ≠ 0 at live
  have fiber (w : Nat) (hw : w < 4*a) (we : w%2=0)
      (wn : rumorSeq 2 (4*a) w d ≠ 0) :
      v ≤ w ∧ w%8=6 ∧ rumorSeq 2 (4*a) w d = rumorSeq 2 (4*a) v d := by
    obtain ⟨y,hy,_,tw,form⟩ := liftEven n a w ha hn hw we
    have tr := shift2 n a y d ha
    rw [tw] at tr
    have ny : rumorSeq 2 n y (2+d) ≠ 0 := fun z => wn (tr.symm.trans z)
    have good : ¬(y<r ∨ y%2=0) := fun p => ny (dead y hy p)
    have fw := form (by omega)
    have same := (only y hy).resolve_left ny
    rw [tr,shift2 n a r d ha] at same
    exact ⟨by omega,by omega,same⟩
  have band : v ≤ a ∨ (a%8=0 ∧ v ≤ 2*a) ∨ 3*a < v := by
    by_cases L : v ≤ a
    · exact Or.inl L
    by_cases U : v ≤ 2*a
    · have e := coincide (collide a v (by omega) U) (show 2 ≤ d by omega)
      have f := fiber (v+a) (by omega) (by omega) (fun z => live (e.trans z))
      omega
    by_cases V : v ≤ 3*a
    · have e := collide a (v-a) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : a ≤ v)] at e
      have g := coincide e (show 2 ≤ d by omega)
      have f := fiber (v-a) (by omega) (by omega) (fun z => live (g.symm.trans z))
      omega
    omega
  have tr (i : Nat) : rumorSeq 2 n r (i+2) = rumorSeq 2 (4*a) v i := by
    rw [Nat.add_comm i 2]; exact shift2 n a r i ha
  have large (i : Nat) (le : i ≤ u) : 2 < rumorSeq 2 (4*a) v i := by
    rw [← tr]; exact before _ (by omega)
  have q := quarter n r u (by omega) he before hit
  rw [tr u] at q
  have gone : ∃ t : Nat, rumorSeq 2 (4*a) v t = 0 := by
    rcases q with q|q
    · exact left a v u d (by omega) (by omega) hv ev band (by omega) (by omega)
        (by omega) (by omega) large (by omega) live fiber
    · exact right a v u d (by omega) (by omega) hv ev band (by omega) (by omega)
        (by omega) (by omega) large (by omega) live fiber
  obtain ⟨t,ht⟩ := gone
  refine ⟨1+t+2, ?_⟩
  rw [Nat.add_assoc 1 t 2, ← unit_restart n r (u+4) hn hit]
  exact keep_zero ((tr t).trans ht) (by omega)

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1
