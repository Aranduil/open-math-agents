import OMAReductions.R_recaman_witness_descent_R2_H2_R1
import Mathlib

-- Credit: @Tina-Sprant
/-!
# Boundary witnesses in a balanced walk

This develops the last-maximum cut of @justinehler in the R2 route
of @lania980. Write a for the boundary height and T for the marked
rises at a. We show two possibilities for the latest witnesses:
a rise with a return of area minus one, or a shared descending
source with a zero-area return. Both return intervals dip to a-3.

The proof also counts the rises at a for which every witness
encounters an ordered dip from a to at most a-3 or a-4. The latter
estimate is extended to the adjacent level without a restriction
on its witnesses. Finally two marked boundary rises force a local
multiplicity alternative and a three-unit gap in the budget.

The residual exclusion for each type of return remains open.
-/

namespace OMA.R_recaman_witness_descent_R2_H2_R1_H2_R1

open Finset OMA.S_recaman_witness_descent

private lemma bp_cross {u : ℕ → ℤ} (hw : IsWalk u) {x : ℤ} {i j : ℕ}
    (le : i ≤ j) (hi : x ≤ u i) (hj : u j < x) :
    ∃ d, i ≤ d ∧ d < j ∧ u (d+1) = u d - 1 ∧ u d = x := by
  induction j, le using Nat.le_induction with
  | base => omega
  | succ j ij ih =>
    by_cases h : u j < x
    · obtain ⟨d, id, dj, dn, dx⟩ := ih h
      exact ⟨d, id, by omega, dn, dx⟩
    · have step := hw j
      exact ⟨j, ij, by omega, by omega, by omega⟩

private lemma bp_single {u : ℕ → ℤ} {x : ℤ} {i j n : ℕ}
    (few : ¬ 2 ≤ (((Finset.range n).filter fun d => u (d+1) = u d - 1).filter
        fun d => u d = x).card)
    (it : i < n) (is : u (i+1) = u i - 1) (ix : u i = x)
    (jt : j < n) (js : u (j+1) = u j - 1) (jx : u j = x) : i = j := by
  by_contra ne
  apply few
  apply Finset.one_lt_card.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr it, is⟩, ix⟩,
         j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jt, js⟩, jx⟩, ne⟩

/-- Two witnessed upward steps from a common height force repeated downcrossings near it. -/
theorem boundary_pair (u : ℕ → ℤ) (hw : IsWalk u) (n : ℕ) (a : ℤ)
    (i j : ℕ) (lt : i < j) (jn : j < n) (hi : u i = a) (hj : u j = a)
    (ui : u (i+1) = u i+1) (_uj : u (j+1) = u j+1)
    (wi : HasWitness u i) (wj : HasWitness u j) :
    let B := (Finset.range n).filter (fun d => u (d+1) = u d - 1)
    2 ≤ (B.filter fun d => u d = a-1).card ∨
    3 ≤ (B.filter fun d => u d = a).card ∨
    (2 ≤ (B.filter fun d => u d = a+1).card ∧
      ∃ v < n, u v = a ∧ u (v+1) = u v+1 ∧ ¬ HasWitness u v) := by
  intro B
  by_cases low : 2 ≤ (B.filter fun d => u d = a-1).card
  · exact Or.inl low
  right
  by_cases high : (2 ≤ (B.filter fun d => u d = a+1).card ∧
      ∃ v < n, u v = a ∧ u (v+1) = u v+1 ∧ ¬ HasWitness u v)
  · exact Or.inr high
  left
  obtain ⟨s, si, ws⟩ := wi
  obtain ⟨r, rj, wr⟩ := wj
  have hs : u s = a-1 := by have h := ws.1; omega
  have hr : u r = a-1 := by have h := wr.1; omega
  obtain ⟨d, sd, di, dd, ds⟩ :=
    OMA.R_recaman_witness_descent_R2_H2_R1.witness_implies_earlier_descent hw si ws
  obtain ⟨e, re, ej, ed, er⟩ :=
    OMA.R_recaman_witness_descent_R2_H2_R1.witness_implies_earlier_descent hw rj wr
  have de : d = e :=
    bp_single (u := u) low (by omega) dd (ds.trans hs) (lt_trans ej jn) ed (er.trans hr)
  have noSecond : ∀ k : ℕ, k < n → u (k+1) = u k - 1 → u k = a-1 → k = d := by
    intro k kn kd kx
    exact bp_single (u := u) low kn kd kx (by omega) dd (ds.trans hs)
  have upper : ∀ k : ℕ, i ≤ k → k ≤ j → a-1 ≤ u k := by
    intro k ik kj
    by_contra! below
    obtain ⟨p, ip, pk, dp, px⟩ :=
      bp_cross (x := a-1) hw ik (by omega) below
    have pd := noSecond p (by omega) dp px
    omega
  have middle : ∀ k : ℕ, min s r ≤ k → k ≤ max s r → a-1 ≤ u k ∧ u k ≤ a := by
    intro k lk ku
    constructor
    · by_contra! below
      have start : a-1 ≤ u (min s r) := by
        rcases le_total s r with t | t
        · rw [min_eq_left t, hs]
        · rw [min_eq_right t, hr]
      obtain ⟨p, _, pk, dp, px⟩ := bp_cross hw lk start below
      have pd := noSecond p (by omega) dp px
      omega
    · by_contra! above
      have fin : u (max s r) < a+1 := by
        rcases le_total s r with t | t
        · rw [max_eq_right t, hr]; omega
        · rw [max_eq_left t, hs]; omega
      obtain ⟨p, _, pk, dp, px⟩ := bp_cross hw ku (by omega : a+1 ≤ u k) fin
      obtain ⟨q, iq, qj, dq, qx⟩ :=
        bp_cross (x := a+1) (i := i+1) (j := j) hw (by omega) (by omega) (by omega)
      have peaks : 2 ≤ (B.filter fun d => u d=a+1).card := by
        apply Finset.one_lt_card.mpr
        exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),dp⟩,px⟩,
          q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),dq⟩,qx⟩,by omega⟩
      have hw' : IsWalk (fun t => -u t) := by
        intro t
        have step := hw t
        dsimp
        omega
      have beg : u (min s r) = a-1 := by
        rcases le_total s r with t | t
        · rw [min_eq_left t, hs]
        · rw [min_eq_right t, hr]
      obtain ⟨v,_,vk,vup,va⟩ := bp_cross (x := -a) hw' lk (by omega) (by omega)
      apply high
      refine ⟨peaks,v,by omega,by omega,by omega,?_⟩
      rintro ⟨l,lv,wlv⟩
      obtain ⟨b,_,bv,bd,bl⟩ :=
        OMA.R_recaman_witness_descent_R2_H2_R1.witness_implies_earlier_descent hw lv wlv
      have hl := wlv.1
      have bd' := noSecond b (by omega) bd (by omega)
      omega
  have ij : i+1 < j := by
    by_contra le
    have eq : i+1 = j := by omega
    rw [eq] at ui
    omega
  have after : 3 ≤ ∑ k ∈ Finset.Ico i j, (u k - (a-1)) := by
    have add := Finset.sum_Ico_consecutive (fun k => u k - (a-1))
      (show i ≤ i+2 by omega) (show i+2 ≤ j by omega)
    have rest : 0 ≤ ∑ k ∈ Finset.Ico (i+2) j, (u k - (a-1)) := by
      apply Finset.sum_nonneg
      intro k hk
      obtain ⟨l, r⟩ := Finset.mem_Ico.mp hk
      exact sub_nonneg.mpr (upper k (by omega) (by omega))
    have start : ∑ k ∈ Finset.Ico i (i+2), (u k - (a-1)) = 3 := by
      rw [Finset.sum_Ico_succ_top (show i ≤ i+1 by omega),
        Finset.sum_Ico_succ_top (le_refl i)]
      simp only [Finset.Ico_self, Finset.sum_empty]
      omega
    omega
  have eq1 := ws.2
  have eq2 := wr.2
  rw [hs] at eq1
  rw [hr] at eq2
  have split := Finset.sum_Ico_consecutive (fun k => u k - (a-1))
    (show r ≤ i by omega) lt.le
  have before : 3 ≤ ∑ k ∈ Finset.Ico s r, (u k - (a-1)) := by
    rcases le_total s r with sr | rs
    · have add := Finset.sum_Ico_consecutive (fun k => u k - (a-1)) sr
        (show r ≤ i by omega)
      omega
    · have add := Finset.sum_Ico_consecutive (fun k => u k - (a-1)) rs si.le
      have pos : 0 ≤ ∑ k ∈ Finset.Ico r s, (u k - (a-1)) := by
        apply Finset.sum_nonneg
        intro k hk
        obtain ⟨l, t⟩ := Finset.mem_Ico.mp hk
        exact sub_nonneg.mpr (middle k (by omega) (by omega)).1
      omega
  let F := (Finset.Ico s r).filter fun k => u k = a
  have bound : (∑ k ∈ Finset.Ico s r, (u k - (a-1))) ≤ (F.card : ℤ) := by
    dsimp only [F]
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨l, t⟩ := Finset.mem_Ico.mp hk
    have kup := (middle k (by omega) (by omega)).2
    split <;> omega
  have subs : F ⊆ B.filter fun k => u k = a := by
    intro k hk
    obtain ⟨hl, ka⟩ := Finset.mem_filter.mp hk
    obtain ⟨l, t⟩ := Finset.mem_Ico.mp hl
    have kup := (middle (k+1) (by omega) (by omega)).2
    have step := hw k
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩, ka⟩
  have cards := Finset.card_le_card subs
  omega

/-- If a segment starts at the height of the eventual marked step, ends
there and has nonpositive area measured one level below it, it must
either drop by three or yield a later witness. -/
private lemma recover (u : ℕ → ℤ) (hw : IsWalk u) {r t : ℕ}
    (rt : r < t) (hr : u r = u t)
    (hn : (∑ i ∈ Ico r t, (u i - (u t-1))) ≤ 0)
    (hf : ∀ i, r ≤ i → i < t → u t-2 ≤ u i) :
    ∃ j, r < j ∧ j < t ∧ WitnessCond u j t := by
  let g (i : ℕ) := u i - (u t-1)
  let A := (Ico (r+1) t).filter fun k => (∑ i ∈ Ico k t, g i) < 0
  have start : (∑ i ∈ Ico (r+1) t, g i) < 0 := by
    have h := sum_Ico_consecutive g (show r ≤ r+1 by omega) rt
    rw [sum_Ico_succ_top (le_refl r)] at h
    simp only [Ico_self,sum_empty,zero_add,show g r = 1 by dsimp [g]; omega] at h
    change (∑ i ∈ Ico r t, g i) ≤ 0 at hn
    omega
  have ne : A.Nonempty := by
    have h : r+1 < t := by
      by_contra! le
      rw [show r+1=t by omega] at start
      simp at start
    exact ⟨r+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,h⟩,start⟩⟩
  let k := A.max' ne
  have km : k ∈ A := A.max'_mem ne
  obtain ⟨kr,neg⟩ := mem_filter.mp km
  obtain ⟨rk,kt⟩ := mem_Ico.mp kr
  have after : 0 ≤ ∑ i ∈ Ico (k+1) t, g i := by
    by_contra! bad
    have hkt : k+1 < t := by
      by_contra! le
      rw [show k+1=t by omega] at bad
      simp at bad
    have h : k+1 ∈ A := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hkt⟩,bad⟩
    exact Nat.not_succ_le_self k (A.le_max' _ h)
  have add := sum_Ico_consecutive g (show k ≤ k+1 by omega) kt
  rw [sum_Ico_succ_top (le_refl k)] at add
  simp only [Ico_self,sum_empty,zero_add] at add
  have low := hf k (by omega) kt
  have gk : g k = u k - (u t-1) := rfl
  have kh : u k = u t-2 := by omega
  have en : (∑ i ∈ Ico k t, g i) = -1 := by omega
  let j := k-1
  have jk : j+1=k := by dsimp [j]; omega
  have step := hw j
  rw [jk] at step
  have floor := hf j (by omega) (by omega)
  have jh : u j = u t-1 := by omega
  have add' := sum_Ico_consecutive g (show j ≤ j+1 by omega) (show j+1 ≤ t by omega)
  rw [sum_Ico_succ_top (le_refl j),jk] at add'
  simp only [Ico_self,sum_empty,zero_add,show g j=0 by dsimp [g]; omega] at add'
  have ne' : j ≠ r := by intro eq; rw [eq] at jh; omega
  refine ⟨j,by omega,by omega,by omega,?_⟩
  rw [jh]
  change (∑ i ∈ Ico j t, g i) = -1
  omega

/-- Use the last witness, regardless of whether it was the one initially
chosen. Every later visit to the target height has strictly positive
suffix area when the forbidden ordered pair is absent. -/
private theorem standard_source (u : ℕ → ℤ) (hw : IsWalk u) {s t : ℕ}
    (st : s < t) (w : WitnessCond u s t)
    (no : ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-2 ≤ u j) :
    ∃ d, d < t ∧ u (d+1) = u d-1 ∧ WitnessCond u d t ∧
      ∀ i, d < i → i < t → u i = u t → 0 < ∑ k ∈ Ico i t, (u k-u d) := by
  let A := (Ico s t).filter fun i => WitnessCond u i t
  have ne : A.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,st⟩,w⟩⟩
  let d := A.max' ne
  have hd : d ∈ A := A.max'_mem ne
  obtain ⟨hm,wd⟩ := mem_filter.mp hd
  obtain ⟨sd,dt⟩ := mem_Ico.mp hm
  have hd' := wd.1
  have pos (i : ℕ) (di : d < i) (it : i < t) (hi : u i=u t) :
      0 < ∑ k ∈ Ico i t, (u k-u d) := by
    by_contra! bad
    rw [show u d=u t-1 by omega] at bad
    obtain ⟨j,ij,jt,wj⟩ := recover u hw it hi bad (fun k h h' => no i k (by omega) h h' hi)
    have hj : j ∈ A := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,jt⟩,wj⟩
    have : j ≤ d := A.le_max' _ hj
    omega
  refine ⟨d,dt,?_,wd,pos⟩
  rcases hw d with up|down
  · have h := sum_Ico_consecutive (fun k => u k-u d) (show d ≤ d+1 by omega) dt
    rw [sum_Ico_succ_top (le_refl d),wd.2] at h
    simp only [Ico_self,sum_empty,zero_add,sub_self] at h
    have lt : d+1 < t := by
      by_contra! le
      rw [show d+1=t by omega] at h
      simp at h
    have hp := pos (d+1) (by omega) lt (by omega)
    omega
  · exact down

/-- All rises that admit a witness avoiding a visit to h followed
by a return to h-3 or below inject into descents from h-1.
The first coordinate here is h, one level lower than in R2. -/
theorem ordered_injection (u : ℕ → ℤ) (hw : IsWalk u) (T : Finset ℕ)
    (ht : ∀ t ∈ T, ∃ s < t, WitnessCond u s t ∧
      ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-2 ≤ u j) :
    ∃ f : ℕ → ℕ, Set.InjOn f (T : Set ℕ) ∧
      ∀ t ∈ T, f t < t ∧ u (f t+1) = u (f t)-1 ∧ WitnessCond u (f t) t := by
  have ex : ∀ t ∈ T, ∃ d, d < t ∧ u (d+1) = u d-1 ∧ WitnessCond u d t ∧
        ∀ i, d < i → i < t → u i = u t → 0 < ∑ k ∈ Ico i t, (u k-u d) := by
    intro t h
    obtain ⟨s,st,w,no⟩ := ht t h
    exact standard_source u hw st w no
  choose! f hf using ex
  have sep (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (ij : i < j) (eq : f i=f j) : False := by
    obtain ⟨fi,_,⟨ui,si⟩,_⟩ := hf i hi
    obtain ⟨_,_,⟨uj,sj⟩,pos⟩ := hf j hj
    rw [eq] at fi ui si
    have p := pos i fi ij (by omega)
    have e := sum_Ico_consecutive (fun k => u k-u (f j)) fi.le ij.le
    omega
  refine ⟨f,?_,fun t h => ⟨(hf t h).1,(hf t h).2.1,(hf t h).2.2.1⟩⟩
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact (sep i j hi hj h eq).elim
  · exact h
  · exact (sep j i hj hi h eq.symm).elim

/-- Excess at one height forces a return segment of one of two exact areas.
Both must drop by at least three after reaching the marked height.
In the second alternative the earlier endpoint is itself marked. -/
theorem shapes (u : ℕ → ℤ) (hw : IsWalk u) (n : ℕ) (a : ℤ) (T : Finset ℕ)
    (ht : ∀ t ∈ T, t < n ∧ u t = a ∧ HasWitness u t)
    (bad : ((((range n).filter fun d => u (d+1) = u d-1).filter fun d => u d = a-1).card < T.card)) :
    (∃ t ∈ T, ∃ s < t, WitnessCond u s t ∧
        (∀ r < t, WitnessCond u r t → r ≤ s) ∧ u (s+1) = a ∧ s+1 < t ∧
        (∑ k ∈ Ico (s+1) t, (u k-(a-1))) = -1 ∧
        ∃ j, s+1 ≤ j ∧ j < t ∧ u j ≤ a-3) ∨
    (∃ t ∈ T, ∃ i ∈ T, i < t ∧ ∃ s < i, u (s+1) = u s-1 ∧
        WitnessCond u s i ∧ WitnessCond u s t ∧
        (∀ r < i, WitnessCond u r i → r ≤ s) ∧
        (∀ r < t, WitnessCond u r t → r ≤ s) ∧
        (∑ k ∈ Ico i t, (u k-(a-1))) = 0 ∧
        ∃ j, i ≤ j ∧ j < t ∧ u j ≤ a-3) := by
  have source (t : ℕ) (h : t ∈ T) :
      ∃ s < t, WitnessCond u s t ∧ ∀ r < t, WitnessCond u r t → r ≤ s := by
    let S := (range t).filter fun s => WitnessCond u s t
    obtain ⟨s,st,ws⟩ := (ht t h).2.2
    have ne : S.Nonempty := ⟨s,mem_filter.mpr ⟨mem_range.mpr st,ws⟩⟩
    have m := mem_filter.mp (S.max'_mem ne)
    exact ⟨_,mem_range.mp m.1,m.2,fun r rt wr => S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr rt,wr⟩)⟩
  choose! f hf using source
  have hgt (t : ℕ) (h : t ∈ T) : u (f t) = a-1 := by
    have := (hf t h).2.1.1
    have := (ht t h).2.1
    omega
  have dip (t : ℕ) (h : t ∈ T) (i : ℕ) (hi : f t < i) (it : i < t)
      (at' : u i = a) (nonpos : (∑ k ∈ Ico i t, (u k-(a-1))) ≤ 0) :
      ∃ j, i ≤ j ∧ j < t ∧ u j ≤ a-3 := by
    by_contra! no
    have eq := (ht t h).2.1
    rw [← eq] at nonpos
    obtain ⟨r,ir,rt,w⟩ := recover u hw it (at'.trans eq.symm) nonpos
      (fun k h1 h2 => by have := no k h1 h2; omega)
    have := (hf t h).2.2 r rt w
    omega
  by_cases up : ∃ t ∈ T, u (f t+1)=u (f t)+1
  · left
    obtain ⟨t,h,rise⟩ := up
    obtain ⟨st,w,last⟩ := hf t h
    have rate := hgt t h
    have ar := w.2
    rw [rate] at ar
    have split := sum_Ico_consecutive (fun k => u k-(a-1)) (show f t ≤ f t+1 by omega) st
    rw [sum_Ico_succ_top (le_refl (f t))] at split
    simp only [Ico_self,sum_empty,zero_add,rate,sub_self] at split
    have val : (∑ k ∈ Ico (f t+1) t, (u k-(a-1))) = -1 := by omega
    have gap : f t+1 < t := by
      by_contra! le
      rw [show f t+1=t by omega] at val
      simp at val
    exact ⟨t,h,f t,st,w,last,by omega,gap,val,dip t h (f t+1) (by omega) gap
      (by omega) (by omega)⟩
  right
  push Not at up
  have dn (t : ℕ) (h : t ∈ T) : u (f t+1)=u (f t)-1 := (hw (f t)).resolve_left (up t h)
  have pair : ∃ i ∈ T, ∃ t ∈ T, i < t ∧ f i = f t := by
    by_contra! no
    have inj : Set.InjOn f (T : Set ℕ) := by
      intro i hi j hj eq
      rcases lt_trichotomy i j with h|h|h
      · exact (no i hi j hj h eq).elim
      · exact h
      · exact (no j hj i hi h eq.symm).elim
    have sub : T.image f ⊆ ((range n).filter fun d => u (d+1) = u d-1).filter
        fun d => u d = a-1 := by
      intro j hj
      obtain ⟨i,h,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        ((hf i h).1.trans (ht i h).1),dn i h⟩,hgt i h⟩
    have bound := card_le_card sub
    rw [card_image_of_injOn inj] at bound
    omega
  obtain ⟨i,hi,t,ht',it,eq⟩ := pair
  obtain ⟨si,wi,mi⟩ := hf i hi
  obtain ⟨_,wt,mt⟩ := hf t ht'
  rw [eq] at si wi mi
  have ai := wi.2
  have at' := wt.2
  rw [hgt t ht'] at ai at'
  have sum := sum_Ico_consecutive (fun k => u k-(a-1)) si.le it.le
  have value : (∑ k ∈ Ico i t, (u k-(a-1)))=0 := by omega
  exact ⟨t,ht',i,hi,it,f t,si,dn t ht',wi,wt,mi,mt,value,
    dip t ht' i si it (ht i hi).2.1 value.le⟩

open Finset

private lemma first_cross {u : ℕ → ℤ} (hw : IsWalk u) {s i : ℕ} {a : ℤ}
    (si : s < i) (hs : u s < a) (hi : a ≤ u i) :
    ∃ j, s < j ∧ j ≤ i ∧ u j = a := by
  let S := (Ioc s i).filter fun j => a ≤ u j
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Ioc.mpr ⟨si,le_rfl⟩,hi⟩⟩
  let j := S.min' ne
  have hj : j ∈ S := S.min'_mem ne
  obtain ⟨m,ge⟩ := mem_filter.mp hj
  obtain ⟨sj,ji⟩ := mem_Ioc.mp m
  have lt : u (j-1) < a := by
    by_contra! h
    have l : s < j-1 := by
      by_contra! bad
      rw [show j-1=s by omega] at h
      omega
    have mem : j-1 ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,h⟩
    have : j ≤ j-1 := S.min'_le _ mem
    omega
  have step := hw (j-1)
  rw [show j-1+1=j by omega] at step
  exact ⟨j,sj,ji,by omega⟩

private lemma left_split (g : ℕ → ℤ) {i j : ℕ} (ij : i < j) :
    g i + (∑ k ∈ Ico (i+1) j, g k) = ∑ k ∈ Ico i j, g k := by
  have h := sum_Ico_consecutive g (show i ≤ i+1 by omega) ij
  rw [sum_Ico_succ_top (le_refl i)] at h
  simpa only [Ico_self,sum_empty,zero_add] using h

/-- Descents immediately preceding the last negative suffix, with a
one-step adjustment when that suffix starts with an upward crossing.
There are two possible levels. The second one needs a three-unit area
budget, which is exactly what two consecutive heights of a rise supply. -/
private lemma pair_source {u : ℕ → ℤ} (hw : IsWalk u) {s t : ℕ}
    (st : s < t) (w : WitnessCond u s t)
    (no : ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-3 ≤ u j) :
    ∃ d, s ≤ d ∧ d < t ∧ u (d+1) = u d-1 ∧
      ((WitnessCond u d t ∧
          ∀ i, d < i → i < t → u t ≤ u i → 0 < ∑ k ∈ Ico i t, (u k-u d)) ∨
        (u d = u t-2 ∧ (∃ i, i < d ∧ u t ≤ u i) ∧ u (d+2) = u d ∧
          -3 ≤ (∑ k ∈ Ico (d+1) t, (u k-(u t-1))) ∧
          (∑ k ∈ Ico (d+1) t, (u k-(u t-1))) < 0 ∧
          ∀ j, d+3 ≤ j → j ≤ t → 0 ≤ ∑ k ∈ Ico j t, (u k-(u t-1)))) := by
  let g (i : ℕ) := u i - (u t-1)
  have defg (i : ℕ) : g i = u i - (u t-1) := rfl
  have hsy := w.1
  have base : u s = u t-1 := by omega
  by_cases pos : ∀ i, s < i → i < t → u t ≤ u i → 0 < ∑ k ∈ Ico i t, (u k-u s)
  · refine ⟨s,le_rfl,st,?_,.inl ⟨w,pos⟩⟩
    rcases hw s with up | down
    · have h := left_split (fun i => u i-u s) st
      rw [w.2] at h
      simp only [sub_self,zero_add] at h
      have lt : s+1 < t := by
        by_contra! le
        rw [show s+1=t by omega] at h
        simp at h
      have := pos (s+1) (by omega) lt (by omega)
      omega
    · exact down
  push Not at pos
  obtain ⟨i,si,it,iy,neg⟩ := pos
  obtain ⟨r,sr,ri,ry⟩ := first_cross hw si (show u s < u t by omega) iy
  have floor (j : ℕ) (ij : i ≤ j) (jt : j < t) : u t-3 ≤ u j :=
    no r j sr.le (ri.trans ij) jt ry
  rw [base] at neg
  change (∑ k ∈ Ico i t, g k) ≤ 0 at neg
  have start : (∑ k ∈ Ico (i+1) t, g k) < 0 := by
    have add := left_split g it
    have := defg i
    omega
  let S := (Ico (i+1) t).filter fun k => (∑ j ∈ Ico k t, g j) < 0
  have ne : S.Nonempty := by
    have lt : i+1 < t := by
      by_contra! le
      rw [show i+1=t by omega] at start
      simp at start
    exact ⟨i+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,lt⟩,start⟩⟩
  let k := S.max' ne
  have km : k ∈ S := S.max'_mem ne
  obtain ⟨m,kn⟩ := mem_filter.mp km
  obtain ⟨ik,kt⟩ := mem_Ico.mp m
  have tail (j : ℕ) (kj : k < j) (jt : j ≤ t) : 0 ≤ ∑ h ∈ Ico j t, g h := by
    rcases jt.eq_or_lt with eq | lt
    · rw [eq]; simp
    · by_contra! bad
      have h : j ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt⟩,bad⟩
      exact (not_le.mpr kj) (S.le_max' j h)
  have add := left_split g kt
  have nn := tail (k+1) (by omega) kt
  have ky := floor k (by omega) kt
  have gk := defg k
  let h := k-1
  have hk : h+1=k := by dsimp [h]; omega
  have step := hw h
  rw [hk] at step
  have hy := floor h (by omega) (by omega)
  by_cases hs : u h = u t-1
  · have low : u k=u h-1 := by omega
    refine ⟨h,by omega,by omega,by rw [hk]; exact low,.inl ⟨⟨by omega,?_⟩,?_⟩⟩
    · have pre := left_split g (show h < t by omega)
      rw [hk,defg h,hs] at pre
      rw [hs]
      change (∑ j ∈ Ico h t, g j) = -1
      omega
    · intro j hj jt uj
      have sum := left_split g jt
      have := tail (j+1) (by omega) jt
      rw [hs]
      change 0 < ∑ l ∈ Ico j t, g l
      rw [defg j] at sum
      omega
  by_cases down : u k = u h-1
  · have uh : u h=u t-2 := by omega
    have ux := hw k
    have bound : u t-3 ≤ u (k+1) := by
      rcases (show k+1 ≤ t from kt).eq_or_lt with eq | lt
      · rw [eq]; omega
      · exact floor _ (by omega) lt
    have ih : i < h := by
      by_contra! le
      rw [show h=i by omega] at uh
      omega
    refine ⟨h,by omega,by omega,by rw [hk]; exact down,.inr ⟨uh,⟨i,ih,iy⟩,?_,?_,?_,?_⟩⟩
    · rw [show h+2=k+1 by omega]
      omega
    · rw [hk]
      change -3 ≤ ∑ j ∈ Ico k t, g j
      omega
    · rw [hk]
      exact kn
    · intro j hj jt
      exact tail j (by omega) jt
  have hh : u h=u t-3 := by omega
  have ih : i < h := by
    by_contra! le
    have eq : h=i := by omega
    rw [eq] at hh
    omega
  let d := h-1
  have dh : d+1=h := by dsimp [d]; omega
  have dd := hw d
  rw [dh] at dd
  have ud := floor d (by omega) (by omega)
  have pre := left_split g (show h < t by omega)
  rw [hk,defg h] at pre
  have idl : i < d := by
    by_contra! le
    have uy : u d=u t-2 := by omega
    rw [show d=i by omega] at uy
    omega
  refine ⟨d,by omega,by omega,by rw [dh]; omega,.inr ⟨by omega,⟨i,idl,iy⟩,?_,?_,?_,?_⟩⟩
  · rw [show d+2=k by omega]
    omega
  · rw [dh]
    change -3 ≤ ∑ j ∈ Ico h t, g j
    omega
  · rw [dh]
    change (∑ j ∈ Ico h t, g j) < 0
    omega
  · intro j hj jt
    exact tail j (by omega) jt

/-- A single target level can be covered by two levels of descents if a
witness never drops by four after returning to the target. -/
private theorem pair_with_high (u : ℕ → ℤ) (hw : IsWalk u) (T : Finset ℕ) (a : ℤ)
    (ht : ∀ t ∈ T, u t = a ∧ u (t+1)=u t+1 ∧ ∃ s < t, WitnessCond u s t ∧
      ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-3 ≤ u j) :
    ∃ f : ℕ → ℕ, Set.InjOn f (T : Set ℕ) ∧ ∀ t ∈ T,
      f t < t ∧ u (f t+1) = u (f t)-1 ∧ (u (f t)=a-1 ∨ (u (f t)=a-2 ∧ ∃ i, i < f t ∧ a ≤ u i)) := by
  let g (k : ℕ) := u k-(a-1)
  have ex : ∀ t ∈ T, ∃ d, d < t ∧ u (d+1) = u d-1 ∧
        ((WitnessCond u d t ∧
          ∀ i, d < i → i < t → u t ≤ u i → 0 < ∑ k ∈ Ico i t, (u k-u d)) ∨
        (u d = a-2 ∧ (∃ i, i < d ∧ a ≤ u i) ∧ u (d+2) = u d ∧
          -3 ≤ (∑ k ∈ Ico (d+1) t, g k) ∧ (∑ k ∈ Ico (d+1) t, g k) < 0 ∧
          ∀ j, d+3 ≤ j → j ≤ t → 0 ≤ ∑ k ∈ Ico j t, g k)) := by
    intro t h
    obtain ⟨eq,_,s,st,w,no⟩ := ht t h
    obtain ⟨d,_,lt,dn,ok⟩ := pair_source hw st w no
    refine ⟨d,lt,dn,?_⟩
    rcases ok with l|r
    · exact .inl l
    · rw [eq] at r
      exact .inr r
  choose! f hf using ex
  have sep (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (ij : i < j) (eq : f i=f j) : False := by
    obtain ⟨di,_,left⟩ := hf i hi
    obtain ⟨_,_,right⟩ := hf j hj
    rw [eq] at di left
    have ai := (ht i hi).1
    have aj := (ht j hj).1
    rcases left with ⟨⟨ui,si⟩,_⟩|⟨ui,_,_,si,_,_⟩ <;>
      rcases right with ⟨⟨uj,sj⟩,pos⟩|⟨uj,_,_,_,sj,tail⟩
    · have p := pos i di ij (by omega)
      have e := sum_Ico_consecutive (fun k => u k-u (f j)) di.le ij.le
      omega
    · omega
    · omega
    · have up := (ht i hi).2.1
      have lt : i+1 < j := by
        by_contra! le
        rw [show i+1=j by omega] at up
        omega
      have v1 : g i = 1 := by dsimp [g]; omega
      have v2 : g (i+1) = 2 := by dsimp [g]; omega
      have e := sum_Ico_consecutive g (show f j+1 ≤ i from di) ij.le
      have x := left_split g ij
      have y := left_split g lt
      have z := tail (i+1+1) (by omega) lt
      rw [v1] at x
      rw [v2] at y
      omega
  refine ⟨f,?_,?_⟩
  · intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j hi hj h eq).elim
    · exact h
    · exact (sep j i hj hi h eq.symm).elim
  · intro t h
    obtain ⟨ft,dn,ok⟩ := hf t h
    refine ⟨ft,dn,?_⟩
    have := (ht t h).1
    rcases ok with ⟨⟨e,_⟩,_⟩|⟨e,high,_⟩
    · exact .inl (by omega)
    · exact .inr ⟨e,high⟩



theorem pair_injection (u : ℕ → ℤ) (hw : IsWalk u) (T : Finset ℕ) (a : ℤ)
    (ht : ∀ t ∈ T, u t = a ∧ u (t+1)=u t+1 ∧ ∃ s < t, WitnessCond u s t ∧
      ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-3 ≤ u j) :
    ∃ f : ℕ → ℕ, Set.InjOn f (T : Set ℕ) ∧ ∀ t ∈ T,
      f t < t ∧ u (f t+1) = u (f t)-1 ∧ (u (f t)=a-1 ∨ u (f t)=a-2) := by
  obtain ⟨f,inj,hf⟩ := pair_with_high u hw T a ht
  refine ⟨f,inj,fun t h => ?_⟩
  obtain ⟨lt,dn,eq⟩ := hf t h
  exact ⟨lt,dn,eq.imp_right And.left⟩

/-- Match all lower rises to descents from the upper level. The only
possible exception has never seen the upper level and gets an earlier
descent from one level below its own height. -/
private lemma lower_assignment (u : ℕ → ℤ) (hw : IsWalk u) (a : ℤ) (R : Finset ℕ)
    (hr : ∀ t ∈ R, u t=a-1 ∧ u (t+1)=u t+1 ∧ HasWitness u t) :
    ∃ g : ℕ → ℕ, Set.InjOn g (R : Set ℕ) ∧ ∀ t ∈ R,
      g t < t ∧ u (g t+1) = u (g t)-1 ∧
        (u (g t)=a ∨ (u (g t)=a-2 ∧ ∀ i < t, u i < a)) := by
  have ex : ∀ t ∈ R, ∃ d, d < t ∧ u (d+1) = u d-1 ∧
        (u d=a ∨ (u d=a-2 ∧ ∀ i < t, u i < a)) ∧
        ∀ q ∈ R, q < t → q < d := by
    intro t h
    obtain ⟨lo,_,s,st,w⟩ := hr t h
    have lt (q : ℕ) (hq : q ∈ R) (qt : q < t) : q+1 < t ∧ u (q+1)=a := by
      obtain ⟨l,up,_⟩ := hr q hq
      have ne : q+1 ≠ t := by intro eq; rw [eq] at up; omega
      exact ⟨by omega,by omega⟩
    by_cases high : ∃ i < t, a ≤ u i
    · obtain ⟨i,it,iy⟩ := high
      let S := (range t).filter fun d => u (d+1)=u d-1 ∧ u d=a
      have ne : S.Nonempty := by
        obtain ⟨d,_,dt,dn,dh⟩ := bp_cross hw it.le iy (by omega : u t<a)
        exact ⟨d,mem_filter.mpr ⟨mem_range.mpr dt,dn,dh⟩⟩
      let d := S.max' ne
      have mem : d ∈ S := S.max'_mem ne
      obtain ⟨m,dn,dh⟩ := mem_filter.mp mem
      refine ⟨d,mem_range.mp m,dn,.inl dh,?_⟩
      intro q hq qt
      obtain ⟨l,up⟩ := lt q hq qt
      obtain ⟨p,qp,pt,pn,ph⟩ := bp_cross hw l.le up.ge (by omega : u t<a)
      have pm : p ∈ S := mem_filter.mpr ⟨mem_range.mpr pt,pn,ph⟩
      have : p ≤ d := S.le_max' _ pm
      omega
    push Not at high
    obtain ⟨d,_,dt,dn,dh⟩ :=
      OMA.R_recaman_witness_descent_R2_H2_R1.witness_implies_earlier_descent hw st w
    have := w.1
    refine ⟨d,dt,dn,.inr ⟨by omega,high⟩,?_⟩
    intro q hq qt
    obtain ⟨l,up⟩ := lt q hq qt
    have := high _ l
    omega
  choose! g hg using ex
  refine ⟨g,?_,fun t h => ⟨(hg t h).1,(hg t h).2.1,(hg t h).2.2.1⟩⟩
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt | same | gt
  · have := (hg j hj).2.2.2 i hi lt
    have := (hg i hi).1
    omega
  · exact same
  · have := (hg i hi).2.2.2 j hj gt
    have := (hg j hj).1
    omega

/-- Two adjacent levels of marked rises share a three-level budget.
Only marks on the upper level need the restriction on ordered dips. -/
theorem adjacent_bound (u : ℕ → ℤ) (hw : IsWalk u) (n : ℕ) (a : ℤ) (T R : Finset ℕ)
    (ht : ∀ t ∈ T, t<n ∧ u t=a ∧ u (t+1)=u t+1 ∧ ∃ s<t, WitnessCond u s t ∧
      ∀ i j, s ≤ i → i ≤ j → j<t → u i = u t → u t-3 ≤ u j)
    (hr : ∀ t ∈ R, t<n ∧ u t=a-1 ∧ u (t+1)=u t+1 ∧ HasWitness u t) :
    let B := (range n).filter fun d => u (d+1)=u d-1
    let C := fun h : ℤ => (B.filter fun d => u d=h).card
    T.card + R.card ≤ C (a-1) + C (a-2) + C a := by
  intro B C
  obtain ⟨f,inj,hf⟩ := pair_with_high u hw T a (fun t h => (ht t h).2)
  obtain ⟨g,jng,hg⟩ := lower_assignment u hw a R (fun t h => (hr t h).2)
  have dis : Disjoint (T.image f) (R.image g) := by
    apply disjoint_left.mpr
    intro d h k
    obtain ⟨t,mem,rfl⟩ := mem_image.mp h
    obtain ⟨q,m,eq⟩ := mem_image.mp k
    obtain ⟨_,_,upper⟩ := hf t mem
    obtain ⟨l,_,lower⟩ := hg q m
    rw [eq] at lower l
    rcases upper with e|⟨e,i,it,hi⟩ <;> rcases lower with x|⟨x,no⟩
    · omega
    · omega
    · omega
    · exact (no i (it.trans l)).not_ge hi
  let F := fun x : ℤ => B.filter fun d => u d=x
  have sub : T.image f ∪ R.image g ⊆ (F (a-1) ∪ F (a-2)) ∪ F a := by
    intro d h
    rcases mem_union.mp h with left|right
    · obtain ⟨t,m,rfl⟩ := mem_image.mp left
      obtain ⟨lt,dn,lev⟩ := hf t m
      have b : f t ∈ B := mem_filter.mpr ⟨mem_range.mpr (lt.trans (ht t m).1),dn⟩
      refine mem_union.mpr (.inl (mem_union.mpr ?_))
      exact lev.imp (fun v => mem_filter.mpr ⟨b,v⟩) (fun v => mem_filter.mpr ⟨b,v.1⟩)
    · obtain ⟨t,m,rfl⟩ := mem_image.mp right
      obtain ⟨lt,dn,lev⟩ := hg t m
      have b : g t ∈ B := mem_filter.mpr ⟨mem_range.mpr (lt.trans (hr t m).1),dn⟩
      rcases lev with v|⟨v,_⟩
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨b,v⟩))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨b,v⟩))))
  rw [← card_image_of_injOn inj,← card_image_of_injOn jng,← card_union_of_disjoint dis]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

open scoped Classical

/-- Every missed payment at a fixed level forces an ordered dip for all
witnesses. Allowing payment at the next lower level forces a deeper dip. -/
theorem count_dips (u : ℕ → ℤ) (hw : IsWalk u) (n : ℕ) (a : ℤ) (T : Finset ℕ)
    (ht : ∀ t ∈ T, t < n ∧ u t = a ∧ u (t+1)=u t+1) :
    let B := (range n).filter fun d => u (d+1) = u d-1
    let C := fun h : ℤ => (B.filter fun d => u d = h).card
    let E := fun k : ℤ => T.filter fun t =>
      ∀ s < t, WitnessCond u s t → ∃ i, ∃ j, s ≤ i ∧ i ≤ j ∧ j < t ∧ u i = a ∧ u j ≤ a-k
    T.card ≤ (E 3).card + C (a-1) ∧
    T.card ≤ (E 4).card + C (a-1) + C (a-2) := by
  intro B C E
  have good (k : ℤ) (t : ℕ) (h : t ∈ T \ E k) :
      ∃ s < t, WitnessCond u s t ∧
        ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-k+1 ≤ u j := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    have y := (ht t mem).2.1
    by_contra! no
    apply out
    refine mem_filter.mpr ⟨mem,?_⟩
    intro s st w
    obtain ⟨i,j,si,ij,jt,h1,h2⟩ := no s st w
    exact ⟨i,j,si,ij,jt,h1.trans y,by omega⟩
  have split (k : ℤ) : T.card = (T \ E k).card + (E k).card :=
    (card_sdiff_add_card_eq_card (show E k ⊆ T from filter_subset _ _)).symm
  have pay (k : ℤ) (t : ℕ) (h : t ∈ T \ E k) (f : ℕ → ℕ)
      (lt : f t < t) (dn : u (f t+1)=u (f t)-1) : f t ∈ B :=
    mem_filter.mpr ⟨mem_range.mpr (lt.trans (ht t (mem_sdiff.mp h).1).1),dn⟩
  constructor
  · have cond (t : ℕ) (h : t ∈ T \ E 3) :
        ∃ s < t, WitnessCond u s t ∧
          ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-2 ≤ u j := by
      obtain ⟨s,st,w,no⟩ := good 3 t h
      refine ⟨s,st,w,fun i j si ij jt hi => ?_⟩
      have := no i j si ij jt hi
      omega
    obtain ⟨f,inj,hf⟩ := ordered_injection u hw (T \ E 3) cond
    have sub : (T \ E 3).image f ⊆ B.filter fun d => u d=a-1 := by
      intro d h
      obtain ⟨t,mem,rfl⟩ := mem_image.mp h
      obtain ⟨lt,dn,⟨eq,_⟩⟩ := hf t mem
      have := (ht t (mem_sdiff.mp mem).1).2.1
      exact mem_filter.mpr ⟨pay 3 t mem f lt dn,by omega⟩
    have bound : (T \ E 3).card ≤ C (a-1) := by
      rw [← card_image_of_injOn inj]
      exact card_le_card sub
    have := split 3
    omega
  · have cond (t : ℕ) (h : t ∈ T \ E 4) :
        u t=a ∧ u (t+1)=u t+1 ∧ ∃ s < t, WitnessCond u s t ∧
          ∀ i j, s ≤ i → i ≤ j → j < t → u i = u t → u t-3 ≤ u j := by
      obtain ⟨s,st,w,no⟩ := good 4 t h
      obtain ⟨_,height,up⟩ := ht t (mem_sdiff.mp h).1
      refine ⟨height,up,s,st,w,fun i j si ij jt hi => ?_⟩
      have := no i j si ij jt hi
      omega
    obtain ⟨f,inj,hf⟩ := pair_injection u hw (T \ E 4) a cond
    have sub : (T \ E 4).image f ⊆
        (B.filter fun d => u d=a-1) ∪ (B.filter fun d => u d=a-2) := by
      intro d h
      obtain ⟨t,mem,rfl⟩ := mem_image.mp h
      obtain ⟨lt,dn,eq⟩ := hf t mem
      have m := pay 4 t mem f lt dn
      exact mem_union.mpr (eq.imp (fun x => mem_filter.mpr ⟨m,x⟩) (fun x => mem_filter.mpr ⟨m,x⟩))
    have bound : (T \ E 4).card ≤ C (a-1) + C (a-2) := by
      rw [← card_image_of_injOn inj]
      exact (card_le_card sub).trans (card_union_le _ _)
    have := split 4
    omega

theorem adjacent_dips (u : ℕ → ℤ) (hw : IsWalk u) (n : ℕ) (a : ℤ) :
    let R := (range n).filter fun t => u (t+1)=u t+1 ∧ HasWitness u t
    let B := (range n).filter fun d => u (d+1) = u d-1
    let T := R.filter fun t => u t=a
    let C := fun h : ℤ => (B.filter fun d => u d = h).card
    let E := fun k : ℤ => T.filter fun t =>
      ∀ s < t, WitnessCond u s t → ∃ i, ∃ j, s ≤ i ∧ i ≤ j ∧ j < t ∧ u i = a ∧ u j ≤ a-k
    T.card + (R.filter fun t => u t=a-1).card ≤ (E 4).card + C (a-1) + C (a-2) + C a := by
  intro R B T C E
  have lev (k : ℤ) (t : ℕ) (h : t ∈ R.filter fun t => u t=k) :
      t<n ∧ u t=k ∧ u (t+1)=u t+1 ∧ HasWitness u t := by
    obtain ⟨r,y⟩ := mem_filter.mp h
    obtain ⟨l,p⟩ := mem_filter.mp r
    exact ⟨mem_range.mp l,y,p⟩
  have good (t : ℕ) (h : t ∈ T \ E 4) :
      t<n ∧ u t=a ∧ u (t+1)=u t+1 ∧ ∃ s<t, WitnessCond u s t ∧
        ∀ i j, s ≤ i → i ≤ j → j<t → u i = u t → u t-3 ≤ u j := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    obtain ⟨l,y,up,_⟩ := lev a t mem
    refine ⟨l,y,up,?_⟩
    by_contra! no
    apply out
    refine mem_filter.mpr ⟨mem,?_⟩
    intro s st w
    obtain ⟨i,j,si,ij,jt,h1,h2⟩ := no s st w
    exact ⟨i,j,si,ij,jt,h1.trans y,by omega⟩
  have card : (T \ E 4).card + (E 4).card = T.card :=
    card_sdiff_add_card_eq_card (show E 4 ⊆ T from filter_subset _ _)
  have bound : (T \ E 4).card + (R.filter fun t => u t=a-1).card ≤
      C (a-1) + C (a-2) + C a :=
    adjacent_bound u hw n a (T \ E 4) (R.filter fun t => u t=a-1) good (lev (a-1))
  omega

/-- A latest witness that steps up and returns with area minus one. -/
def H1 : Prop :=
  ∀ u : ℕ → ℤ, IsWalk u → ∀ n : ℕ,
    (∀ m ≤ n, W u m ≤ D u m) → W u n = D u n →
    (∀ m ≤ n, u m ≤ u n) → u (n+1) = u n+1 →
    let R := (range n).filter fun t => u (t+1)=u t+1 ∧ HasWitness u t
    let B := (range n).filter fun d => u (d+1)=u d-1
    let U := (range n).filter fun t => u (t+1)=u t+1 ∧ ¬ HasWitness u t
    let Φ := fun z : ℤ =>
      ((B.filter fun d => u d+1 < z).card : ℤ) - (R.filter fun t => u t < z).card
    ∀ a : ℤ, 0 ≤ Φ a → (∀ z ≤ a, Φ z ≤ Φ a) → (∀ z, a < z → z ≤ u n → Φ z < Φ a) →
    let T := R.filter fun t => u t=a
    let C := fun h : ℤ => (B.filter fun d => u d = h).card
    let E := fun k : ℤ => T.filter fun t =>
      ∀ s < t, WitnessCond u s t → ∃ i, ∃ j, s ≤ i ∧ i ≤ j ∧ j < t ∧ u i = a ∧ u j ≤ a-k
    1 ≤ C (a-1) → C (a-1) < T.card →
    ((U.filter fun t => a ≤ u t).card : ℤ) + C (a-1) + C a + Φ a = u n - max a (u 0) →
    Φ a + 2 ≤ (((R.filter fun t => a ≤ u t ∧ ∀ s < t, WitnessCond u s t →
      ∃ i < t, ∃ j < t, s ≤ i ∧ i ≤ j ∧ u i = u s+2 ∧ u j ≤ u s-2).card) : ℤ) →
    1 ≤ C (a-2) → 1 ≤ C a → 1 ≤ C (a+1) → 1 ≤ C (u n-1) →
    max a (u 0) + Φ a + 3 ≤ u n →
    (2 ≤ C (a-1) ∨ 3 ≤ C a ∨ (2 ≤ C (a+1) ∧ ∃ v ∈ U, u v=a)) →
    (T.card ≤ (E 3).card + C (a-1) ∧
    T.card ≤ (E 4).card + C (a-1) + C (a-2)) →
    T.card + (R.filter fun t => u t=a-1).card ≤ (E 4).card + C (a-1) + C (a-2) + C a →
    (∃ t ∈ T, ∃ s < t, WitnessCond u s t ∧
        (∀ r < t, WitnessCond u r t → r ≤ s) ∧ u (s+1) = a ∧ s+1 < t ∧
        (∑ k ∈ Ico (s+1) t, (u k-(a-1))) = -1 ∧
        ∃ j, s+1 ≤ j ∧ j < t ∧ u j ≤ a-3) → ¬ HasWitness u n

/-- Two marked rises sharing their latest witness, enclosing zero area. -/
def H2 : Prop :=
  ∀ u : ℕ → ℤ, IsWalk u → ∀ n : ℕ,
    (∀ m ≤ n, W u m ≤ D u m) → W u n = D u n →
    (∀ m ≤ n, u m ≤ u n) → u (n+1) = u n+1 →
    let R := (range n).filter fun t => u (t+1)=u t+1 ∧ HasWitness u t
    let B := (range n).filter fun d => u (d+1)=u d-1
    let U := (range n).filter fun t => u (t+1)=u t+1 ∧ ¬ HasWitness u t
    let Φ := fun z : ℤ =>
      ((B.filter fun d => u d+1 < z).card : ℤ) - (R.filter fun t => u t < z).card
    ∀ a : ℤ, 0 ≤ Φ a → (∀ z ≤ a, Φ z ≤ Φ a) → (∀ z, a < z → z ≤ u n → Φ z < Φ a) →
    let T := R.filter fun t => u t=a
    let C := fun h : ℤ => (B.filter fun d => u d = h).card
    let E := fun k : ℤ => T.filter fun t =>
      ∀ s < t, WitnessCond u s t → ∃ i, ∃ j, s ≤ i ∧ i ≤ j ∧ j < t ∧ u i = a ∧ u j ≤ a-k
    2 ≤ C (a-1) → C (a-1) < T.card →
    ((U.filter fun t => a ≤ u t).card : ℤ) + C (a-1) + C a + Φ a = u n - max a (u 0) →
    Φ a + 2 ≤ (((R.filter fun t => a ≤ u t ∧ ∀ s < t, WitnessCond u s t →
      ∃ i < t, ∃ j < t, s ≤ i ∧ i ≤ j ∧ u i = u s+2 ∧ u j ≤ u s-2).card) : ℤ) →
    1 ≤ C (a-2) → 1 ≤ C a → 1 ≤ C (a+1) → 1 ≤ C (u n-1) →
    max a (u 0) + Φ a + 3 ≤ u n →
    (T.card ≤ (E 3).card + C (a-1) ∧
    T.card ≤ (E 4).card + C (a-1) + C (a-2)) →
    T.card + (R.filter fun t => u t=a-1).card ≤ (E 4).card + C (a-1) + C (a-2) + C a →
    (∃ t ∈ T, ∃ i ∈ T, i < t ∧ ∃ s < i, u (s+1) = u s-1 ∧
        WitnessCond u s i ∧ WitnessCond u s t ∧
        (∀ r < i, WitnessCond u r i → r ≤ s) ∧
        (∀ r < t, WitnessCond u r t → r ≤ s) ∧
        (∑ k ∈ Ico i t, (u k-(a-1))) = 0 ∧
        ∃ j, i ≤ j ∧ j < t ∧ u j ≤ a-3) → ¬ HasWitness u n

theorem main : H1 → H2 → OMA.R_recaman_witness_descent_R2_H2_R1.H2 := by
  intro riseCase returnCase u hw n safe bal record up R B U Φ a _aH nonneg left right one excess
    budget deep mark
  let T := R.filter fun t => u t=a
  let C := fun h : ℤ => (B.filter fun d => u d = h).card
  let E := fun k : ℤ => T.filter fun t =>
      ∀ s < t, WitnessCond u s t → ∃ i, ∃ j, s ≤ i ∧ i ≤ j ∧ j < t ∧ u i = a ∧ u j ≤ a-k
  change 1 ≤ C (a-1) at one
  change C (a-1) < T.card at excess
  change ((U.filter fun t => a ≤ u t).card : ℤ) + C (a-1) + C a + Φ a = u n - max a (u 0) at budget
  have ht (t : ℕ) (h : t ∈ T) : t < n ∧ u t=a ∧ u (t+1)=u t+1 ∧ HasWitness u t := by
    obtain ⟨r,y⟩ := mem_filter.mp h
    obtain ⟨lt,step⟩ := mem_filter.mp r
    exact ⟨mem_range.mp lt,y,step⟩
  have counts : T.card ≤ (E 3).card + C (a-1) ∧
    T.card ≤ (E 4).card + C (a-1) + C (a-2) :=
    count_dips u hw n a T fun t h => ⟨(ht t h).1,(ht t h).2.1,(ht t h).2.2.1⟩
  have adjacent : T.card + (R.filter fun t => u t=a-1).card ≤ (E 4).card + C (a-1) + C (a-2) + C a :=
    adjacent_dips u hw n a
  have force : 0 < (E 3).card := by have := counts.1; omega
  have cross (h : ℤ) (i j : ℕ) (ij : i ≤ j) (jn : j < n) (hi : h ≤ u i) (hj : u j < h) :
      1 ≤ C h := by
    obtain ⟨d,_,dj,dn,eq⟩ := bp_cross hw ij hi hj
    exact card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (dj.trans jn),dn⟩,eq⟩⟩
  have hit : 1 ≤ C (a-2) ∧ 1 ≤ C a := by
    obtain ⟨t,mem⟩ := card_pos.mp force
    obtain ⟨h,bad⟩ := mem_filter.mp mem
    obtain ⟨tn,_,_,s,st,w⟩ := ht t h
    obtain ⟨i,j,_,ij,jt,hi,hj⟩ := bad s st w
    exact ⟨cross _ i j ij (jt.trans tn) (by omega) (by omega),
      cross _ i j ij (jt.trans tn) hi.ge (by omega)⟩
  have top : 1 ≤ C (u n-1) := by
    obtain ⟨s,sn,w⟩ := mark
    obtain ⟨d,_,lt,dn,e⟩ :=
      OMA.R_recaman_witness_descent_R2_H2_R1.witness_implies_earlier_descent hw sn w
    have := w.1
    exact card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr lt,dn⟩,by omega⟩⟩
  have two : ∃ i ∈ T, ∃ j ∈ T, i < j := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
    rcases ne.lt_or_gt with l|l
    · exact ⟨i,hi,j,hj,l⟩
    · exact ⟨j,hj,i,hi,l⟩
  obtain ⟨i,hi,j,hj,lt⟩ := two
  obtain ⟨_,si,ui,wi⟩ := ht i hi
  obtain ⟨jn,sj,uj,wj⟩ := ht j hj
  have peak := cross (a+1) (i+1) j lt jn (by omega) (by omega)
  have pair : (2 ≤ C (a-1) ∨ 3 ≤ C a ∨ (2 ≤ C (a+1) ∧ ∃ v ∈ U, u v=a)) := by
    rcases boundary_pair u hw n a i j lt jn si sj ui uj wi wj with l|l|⟨l,v,ltv,hv,step,out⟩
    · exact Or.inl l
    · exact Or.inr (Or.inl l)
    · exact Or.inr (Or.inr ⟨l,v,mem_filter.mpr ⟨mem_range.mpr ltv,step,out⟩,hv⟩)
  have space : max a (u 0) + Φ a + 3 ≤ u n := by
    rcases pair with l|l|⟨_,v,mv,hv⟩
    · omega
    · omega
    · have u0 : 0 < (U.filter fun t => a ≤ u t).card :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨mv,hv.ge⟩⟩
      omega
  have hT (t : ℕ) (h : t ∈ T) : t < n ∧ u t = a ∧ HasWitness u t :=
    ⟨(ht t h).1,(ht t h).2.1,(ht t h).2.2.2⟩
  rcases shapes u hw n a T hT excess with A|Z
  · exact riseCase u hw n safe bal record up a nonneg left right one excess budget deep
      hit.1 hit.2 peak top space pair counts adjacent A mark
  · have second : 2 ≤ C (a-1) := by
      obtain ⟨t,mt,r,mr,rt,s,sr,dn,wi,_,_,_,_,k,rk,kt,hk⟩ := Z
      obtain ⟨tn,_,_⟩ := hT t mt
      obtain ⟨_,hr,_⟩ := hT r mr
      obtain ⟨d,rd,dk,down,hd⟩ := bp_cross (x := a-1) hw rk (by omega) (by omega)
      have := wi.1
      apply one_lt_card.mpr
      exact ⟨s,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),dn⟩,by omega⟩,
        d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),down⟩,hd⟩,by omega⟩
    exact returnCase u hw n safe bal record up a nonneg left right second excess budget deep
      hit.1 hit.2 peak top space counts adjacent Z mark

end OMA.R_recaman_witness_descent_R2_H2_R1_H2_R1
