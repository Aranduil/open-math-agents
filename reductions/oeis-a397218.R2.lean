import OMAStatements.S_oeis_a397218
import Mathlib

/-!
# Large shared primes and the greedy triangle of Scott R. Shannon

Source https://oeis.org/A397218 with the neighbor convention of A397219.
Statement by @Alienchisel.

For a missing value d and a cutoff M ≥ d, look at entries d*k with
k coprime to M!. Their gcd with M! is exactly d. Every such entry
must have an earlier neighbor sharing no prime up to M. With at most
d exceptions it also has a later such neighbor. Both contacts must
use prime factors above M. The finite inequality below charges each
k in a whole interval to a gap, such a cell, or a small child.

The two separate questions are a density estimate for the labels
and a tail estimate for shared factors along edges. The density
question is inspired by ava (@mk1over137-source), who proved
prefix density for the distinct alternating triangle A394409.
https://github.com/mk1over137-source/open-math-agents/blob/bc426b30f4218e493b4c59a8ba57cf81acd85f33/A394409Coverage.lean
That theorem does not apply directly to this triangle.
-/

namespace OMA.R_oeis_a397218_R2

open OMA.S_oeis_a397218
open scoped Classical

/-- After s complete rows, all but a vanishing fraction of the
numbers from 1 to the number of cells have occurred. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 = 1 →
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c)) →
    ∀ B : ℕ, ∃ T : ℕ, ∀ s ≥ T,
      let N := s*(s+1)/2
      let V := (Finset.range s).biUnion fun r => (Finset.range (r+1)).image (a r)
      B * (Finset.Icc 1 N \ V).card < N

/-- For each fixed D one can choose a cutoff M and arbitrarily long
prefixes with few cells whose gcd with M! is between 2 and D yet
coprime to both an earlier and a later neighbor. We allow D extra
cells at the small end. The comparison count is the number
of integers up to N/D free of prime factors at or below M. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 = 1 →
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c)) →
    ∀ D : ℕ, 2 ≤ D → ∃ M ≥ D, ∀ T : ℕ, ∃ s ≥ T,
      let N := s*(s+1)/2
      let E := (Finset.range s).biUnion fun r =>
        ((Finset.range (r+1)).filter fun c =>
          let b := Nat.gcd (a r c) (Nat.factorial M)
          1 < b ∧ b ≤ D ∧
            (∃ i j, j ≤ i ∧ Earlier r c i j ∧ UpperOrLeftNeighbor r c i j ∧
              Nat.Coprime b (a i j)) ∧
            (∃ i j, j ≤ i ∧ Earlier i j r c ∧ UpperOrLeftNeighbor i j r c ∧
              Nat.Coprime b (a i j))).image (a r)
      2 * (E.card + D) < ((Finset.Icc 1 (N/D)).filter fun k => k.Coprime (Nat.factorial M)).card

/-- Multiplication by a cofactor coprime to the modulus preserves
the small part of an entry. -/
lemma exact_gcd {D F k : ℕ} (hD : D ∣ F) (hk : 0 < k) (hc : k.Coprime F) :
    Nat.gcd (D*k) F = D := by
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd (dvd_mul_right _ _) hD)
  have hg := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (D*k) F) hc.symm
  exact Nat.dvd_of_mul_dvd_mul_right hk
    (hg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (dvd_mul_left _ _))

/-- The arithmetic progression F*i+1 is enough for the positive
density needed at any fixed modulus, without a sieve estimate. -/
lemma rough_count {D F : ℕ} (N : ℕ) (hD : 0 < D) (hF : 0 < F) :
    N < D*F*(((Finset.Icc 1 (N/D)).filter fun k => k.Coprime F).card+1) := by
  let R := (Finset.Icc 1 (N/D)).filter fun k => k.Coprime F
  by_contra! h
  change D*F*(R.card+1) ≤ N at h
  have sub : (Finset.range (R.card+1)).image (fun i => F*i+1) ⊆ R := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    have hi' : i ≤ R.card := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,?_⟩,?_⟩
    · apply (Nat.le_div_iff_mul_le hD).mpr
      rw [Nat.mul_comm]
      rw [Nat.mul_assoc] at h
      have hh := Nat.mul_le_mul_left F hi'
      rw [Nat.mul_add, Nat.mul_one] at h
      exact (Nat.mul_le_mul_left D (by omega : F*i+1 ≤ F*R.card+F)).trans h
    · have hleft := Nat.gcd_dvd_left (F*i+1) F
      have hright := Nat.gcd_dvd_right (F*i+1) F
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (hright.trans (dvd_mul_right _ i))).mpr hleft)
  have inj : Function.Injective (fun i : ℕ => F*i+1) :=
    fun i j he => Nat.eq_of_mul_eq_mul_left hF (Nat.add_right_cancel he)
  have hcount := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range] at hcount
  exact Nat.not_succ_le_self _ hcount

-- The construction through exists_grid and the positivity and injectivity
-- lemmas through grid_injective are by @vick33, from the merged R1.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a397218.R1.lean

private theorem rank_lt {r c s d : ℕ} (hd : d ≤ s) (h : Earlier r c s d) :
    s*s+d < r*r+c := by
  rcases h with h|⟨rfl,h⟩
  · have := Nat.mul_self_le_mul_self (show s+1 ≤ r by omega)
    nlinarith
  · omega

private theorem exists_eligible (a : ℕ → ℕ → ℕ) (r c : ℕ) :
    ∃ v, Eligible a r c v := by
  classical
  let S := (Finset.range (r+1)).product (Finset.range (r+1))
  let B := S.sup (fun p => a p.1 p.2)
  have hb : ∀ s d, d ≤ s → Earlier r c s d → a s d ≤ B := by
    intro s d hd he
    have hsr : s ≤ r := by rcases he with h|⟨h,_⟩ <;> omega
    apply Finset.le_sup (f:=fun p : ℕ×ℕ => a p.1 p.2) (b:=(s,d))
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  have hf := Nat.self_le_factorial (B+2)
  refine ⟨(B+2).factorial,by omega,?_,?_⟩
  · intro s d hd he
    have := hb s d hd he
    omega
  · intro s d hd he _
    have h := hb s d hd he
    by_cases hz : a s d=0
    · right
      simp [hz]
    by_cases ho : a s d=1
    · exact Or.inl ho
    · right
      rw [Nat.gcd_eq_right (Nat.dvd_factorial (by omega) (by omega))]
      omega

private theorem eligible_congr {a b : ℕ → ℕ → ℕ} {r c v : ℕ}
    (h : ∀ s d, d ≤ s → Earlier r c s d → a s d=b s d) :
    Eligible a r c v ↔ Eligible b r c v := by
  constructor
  · rintro ⟨hp,hu,hn⟩
    exact ⟨hp,fun s d hd he => (h s d hd he) ▸ hu s d hd he,
      fun s d hd he => (h s d hd he) ▸ hn s d hd he⟩
  · rintro ⟨hp,hu,hn⟩
    exact ⟨hp,fun s d hd he => (h s d hd he).symm ▸ hu s d hd he,
      fun s d hd he => (h s d hd he).symm ▸ hn s d hd he⟩

/-- Existence of the actual row-major least-eligible construction. -/
theorem exists_grid : ∃ grid : ℕ → ℕ → ℕ, grid 0 0=1 ∧
    ∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible grid r c v} (grid r c) := by
  classical
  let rank (z : ℕ×ℕ) := z.1*z.1+z.2
  let rel (z w : ℕ×ℕ) := rank z < rank w
  have wf : WellFounded rel := (measure rank).wf
  let step (w : ℕ×ℕ) (previous : ∀ z, rel z w → ℕ) : ℕ :=
    if w.1=0 then 1 else sInf {v | Eligible
      (fun s d => if h : d ≤ s ∧ Earlier w.1 w.2 s d
        then previous (s,d) (rank_lt h.1 h.2) else 1) w.1 w.2 v}
  let F : (ℕ×ℕ) → ℕ := wf.fix step
  have eqn (r c : ℕ) : F (r,c) = step (r,c) (fun z _ => F z) :=
    wf.fix_eq step (r,c)
  let grid (r c : ℕ) := F (r,c)
  refine ⟨grid,?_,?_⟩
  · change F (0,0)=1
    rw [eqn]
    simp [step]
  · intro r c hr _hc
    have hg : grid r c = sInf {v | Eligible grid r c v} := by
      change F (r,c) = _
      rw [eqn]
      dsimp only [step,Prod.fst,Prod.snd]
      rw [if_neg (by omega)]
      congr 1
      ext v
      apply eligible_congr
      intro s d hd he
      simp [hd,he,grid]
    rw [hg]
    exact ⟨Nat.sInf_mem (exists_eligible _ _ _),fun _ h => Nat.sInf_le h⟩


section
variable {grid : ℕ → ℕ → ℕ} (grid_top : grid 0 0=1)
  (greedy : ∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible grid r c v} (grid r c))
include grid_top greedy

theorem grid_positive {r c : ℕ} (hc : c ≤ r) : 0 < grid r c := by
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · obtain rfl : c=0 := by omega
    simp [grid_top]
  · exact (greedy (c:=c) hr hc).1.1

omit grid_top in
theorem earlier_ne {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s) (he : Earlier r c s d) : grid s d≠grid r c := by
  by_cases hr : r=0
  · rcases he with h|⟨h,hh⟩ <;> omega
  · exact (greedy (c:=c) (by omega : 0 < r) hc).1.2.1 s d hd he

omit grid_top in
theorem grid_injective : Set.InjOn (fun p : ℕ×ℕ => grid p.1 p.2) {p | p.2 ≤ p.1} := by
  rintro ⟨r,c⟩ hc ⟨s,d⟩ hd he
  change grid r c=grid s d at he
  change c ≤ r at hc
  change d ≤ s at hd
  rcases lt_trichotomy r s with h|rfl|h
  · exact ((earlier_ne greedy) hd hc (Or.inl h) he).elim
  · rcases lt_trichotomy c d with h|rfl|h
    · exact ((earlier_ne greedy) hd hc (Or.inr ⟨rfl,h⟩) he).elim
    · rfl
    · exact ((earlier_ne greedy) hc hd (Or.inr ⟨rfl,h⟩) he.symm).elim
  · exact ((earlier_ne greedy) hc hd (Or.inl h) he.symm).elim


end

/-- A missing d has a coprime earlier neighbor at every cell over d. -/
lemma obstruction {a : ℕ → ℕ → ℕ} (a0 : a 0 0 = 1)
    (greedy : ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c))
    {D r c : ℕ} (hD : 1 < D)
    (miss : ¬∃ i j, j ≤ i ∧ a i j = D) (hc : c ≤ r) (large : D < a r c) :
    ∃ i j, j ≤ i ∧ Earlier r c i j ∧ UpperOrLeftNeighbor r c i j ∧
      Nat.Coprime D (a i j) := by
  have hr : 0 < r := by
    by_contra! h
    obtain rfl : r = 0 := by omega
    obtain rfl : c = 0 := by omega
    omega
  by_contra no
  apply large.not_ge
  apply (greedy r c hr hc).2
  refine ⟨by omega, fun i j hj _ hij => miss ⟨i,j,hj,hij⟩, ?_⟩
  intro i j hj he hn
  right
  have hp := Nat.gcd_pos_of_pos_left (a i j) (show 0 < D by omega)
  have ne : D.gcd (a i j) ≠ 1 := fun h => no ⟨i,j,hj,he,hn,h⟩
  omega

/-- At the next cell on the southeast diagonal, the current entry
cannot itself be the required coprime neighbor. Each of the other
two possibilities is later than and adjacent to the current cell.
The right boundary has just one of these possibilities. -/
lemma forward_obstruction {a : ℕ → ℕ → ℕ} (a0 : a 0 0 = 1)
    (greedy : ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c))
    {D r c : ℕ} (hD : 1 < D)
    (miss : ¬∃ i j, j ≤ i ∧ a i j = D) (hc : c ≤ r) (hd : D ∣ a r c)
    (large : D < a (r+1) (c+1)) :
    ∃ i j, j ≤ i ∧ Earlier i j r c ∧ UpperOrLeftNeighbor i j r c ∧
      Nat.Coprime D (a i j) := by
  obtain ⟨i,j,hj,_,hn,hcop⟩ :=
    obstruction a0 greedy hD miss (Nat.succ_le_succ hc) large
  have ne : i = r → j ≠ c := by
    rintro rfl rfl
    change Nat.gcd D (a i j) = 1 at hcop
    rw [Nat.gcd_eq_left hd] at hcop
    omega
  refine ⟨i,j,hj,?_,?_,hcop⟩
  · unfold Earlier
    unfold UpperOrLeftNeighbor at hn
    omega
  · unfold UpperOrLeftNeighbor at *
    omega

/-- Charging a cell to its southeast child costs at most D cells
if only children with value at most D are allowed. -/
lemma small_children {a : ℕ → ℕ → ℕ} (a0 : a 0 0 = 1)
    (greedy : ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c))
    (s D : ℕ) :
    ((Finset.range s).biUnion fun r =>
      ((Finset.range (r+1)).filter fun c => a (r+1) (c+1) ≤ D).image (a r)).card ≤ D := by
  let L := (Finset.range s).biUnion fun r =>
    ((Finset.range (r+1)).filter fun c => a (r+1) (c+1) ≤ D).image (a r)
  have lift (x : ℕ) (hx : x ∈ L) :
      ∃ r c, c ≤ r ∧ a r c = x ∧ a (r+1) (c+1) ≤ D := by
    obtain ⟨r,_,h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hc
    exact ⟨r,c,Nat.le_of_lt_succ (Finset.mem_range.mp hr),he,hl⟩
  choose! r c h using lift
  let f (x : ℕ) := a (r x+1) (c x+1)
  have ge {i j : ℕ} : 0 < i → j ≤ i → IsLeast {v | Eligible a i j v} (a i j) :=
    greedy i j
  have le : L.card ≤ (Finset.Icc 1 D).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_Icc.mpr
        ⟨grid_positive a0 (@ge) (Nat.succ_le_succ (h x hx).1), (h x hx).2.2⟩
    · intro x hx y hy he
      have eq := grid_injective (@ge)
        (show (r x+1,c x+1) ∈ {p : ℕ × ℕ | p.2 ≤ p.1} from Nat.succ_le_succ (h x hx).1)
        (show (r y+1,c y+1) ∈ {p : ℕ × ℕ | p.2 ≤ p.1} from Nat.succ_le_succ (h y hy).1)
        he
      have hrc := Prod.mk.inj eq
      rw [← (h x hx).2.1, ← (h y hy).2.1, Nat.succ.inj hrc.1, Nat.succ.inj hrc.2]
  simpa [Nat.card_Icc,L] using le

-- Finite obstruction inequality, before taking any density limit.
set_option maxHeartbeats 800000 in
lemma charge {a : ℕ → ℕ → ℕ} (a0 : a 0 0 = 1)
    (greedy : ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c))
    {D M : ℕ} (hD : 1 < D) (hM : D ≤ M)
    (miss : ¬∃ i j, j ≤ i ∧ a i j = D) (s N : ℕ) :
    let V := (Finset.range s).biUnion fun r => (Finset.range (r+1)).image (a r)
    let E := (Finset.range s).biUnion fun r =>
      ((Finset.range (r+1)).filter fun c =>
        let b := Nat.gcd (a r c) (Nat.factorial M)
        1 < b ∧ b ≤ D ∧
          (∃ i j, j ≤ i ∧ Earlier r c i j ∧ UpperOrLeftNeighbor r c i j ∧
            Nat.Coprime b (a i j)) ∧
          (∃ i j, j ≤ i ∧ Earlier i j r c ∧ UpperOrLeftNeighbor i j r c ∧
            Nat.Coprime b (a i j))).image (a r)
    ((Finset.Icc 1 (N/D)).filter fun k => k.Coprime (Nat.factorial M)).card ≤
      (Finset.Icc 1 N \ V).card + E.card + D := by
  intro V E
  let R := (Finset.Icc 1 (N/D)).filter fun k => k.Coprime (Nat.factorial M)
  let G := Finset.Icc 1 N \ V
  let L := (Finset.range s).biUnion fun r =>
    ((Finset.range (r+1)).filter fun c => a (r+1) (c+1) ≤ D).image (a r)
  have hpos : 0 < D := by omega
  have sub : R.image (fun k => D*k) ⊆ G ∪ E ∪ L := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hkk,hr⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hkk
    by_cases h : D*k ∈ V
    · obtain ⟨r,hs,hh⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c,hc,hval⟩ := Finset.mem_image.mp hh
      have hc' : c ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
      by_cases hl : a (r+1) (c+1) ≤ D
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨r,hs,Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hl⟩,hval⟩⟩))
      have neq : k ≠ 1 := by
        intro he
        exact miss ⟨r,c,hc',by simpa [he] using hval⟩
      have large : D < a r c := by
        rw [hval]
        simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < k) hpos
      have hg : Nat.gcd (a r c) (Nat.factorial M) = D := by
        rw [hval]
        exact exact_gcd (Nat.dvd_factorial hpos hM) hk1 hr
      have hd : D ∣ a r c := ⟨k,hval⟩
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_biUnion.mpr ⟨r,hs,Finset.mem_image.mpr
          ⟨c,Finset.mem_filter.mpr ⟨hc,?_⟩,hval⟩⟩))))
      dsimp only
      rw [hg]
      exact ⟨hD,le_rfl,obstruction a0 greedy hD miss hc' large,
        forward_obstruction a0 greedy hD miss hc' hd (lt_of_not_ge hl)⟩
    · have hhi := (Nat.le_div_iff_mul_le hpos).mp hk2
      rw [Nat.mul_comm] at hhi
      have hin : D*k ∈ G := Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hpos hk1, hhi⟩, h⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hin)))
  have count := Finset.card_le_card sub
  have inj : Function.Injective (fun k => D*k) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hpos he
  rw [Finset.card_image_of_injective _ inj] at count
  exact count.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (small_children a0 greedy s D)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397218.main := by
  intro density estimates
  obtain ⟨a,a0,greedy⟩ := exists_grid
  have rule := fun r c => @greedy r c
  refine ⟨a,a0,rule,?_,grid_injective (@greedy),?_⟩
  · rintro ⟨r,c⟩ hc
    exact grid_positive a0 (@greedy) (show c ≤ r from hc)
  · intro D hD
    change 0 < D at hD
    by_cases hit : ∃ i j, j ≤ i ∧ a i j = D
    · obtain ⟨i,j,hj,he⟩ := hit
      exact ⟨(i,j),hj,he⟩
    have hD' : 1 < D := by
      by_contra! h
      exact hit ⟨0,0,le_rfl,by omega⟩
    obtain ⟨M,hM,test⟩ := estimates a a0 rule D hD'
    obtain ⟨T,small⟩ := density a a0 rule (2*(D*Nat.factorial M))
    obtain ⟨s,hs,he⟩ := test T
    let N := s*(s+1)/2
    have hc := charge a0 rule hD' hM hit s N
    have hg := small s hs
    have hr := rough_count N hD (Nat.factorial_pos M)
    have h := hg.trans hr
    rw [Nat.mul_comm 2, Nat.mul_assoc] at h
    have h' := Nat.lt_of_mul_lt_mul_left h
    dsimp only [N] at hc he h'
    omega

end OMA.R_oeis_a397218_R2
