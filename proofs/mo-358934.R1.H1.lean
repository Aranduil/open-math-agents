import OMAReductions.R_mo_358934_R1

open OMA.S_mo_358934

private def pairW (a b : ℕ) (ha : 0 < a := by omega) (hb : 0 < b := by omega) :
    World := ⟨⟨a,ha⟩,⟨b,hb⟩⟩

private def schedule (n : ℕ) : Turn :=
  ⟨nextPlayer n,if n < 5 then .doesNotKnowNumbers else .knewPrevious⟩

private noncomputable def stage : ℕ → PublicState
  | 0 => initialState
  | n+1 => publicUpdate (stage n) (schedule n)

private noncomputable def live (n : ℕ) : Set World := (stage n).possible

private theorem updateLive (n : ℕ) (w : World) : w ∈ live (n+1) ↔
    w ∈ live n ∧ claimTruth (stage n) (nextPlayer n) (schedule n).claim w := by
  rw [live,stage]
  rfl

private theorem firstFive (n : ℕ) (h : n < 5) (w : World) : w ∈ live (n+1) ↔
    w ∈ live n ∧ ¬ knowsNumbers (live n) (nextPlayer n) w := by
  rw [updateLive]
  simp only [schedule,if_pos h,claimTruth,live]

private theorem twoWorlds {K : Set World} {p : Player} {w u v : World}
    (hu : u ∈ K) (hv : v ∈ K) (au : observation p u = observation p w)
    (av : observation p v = observation p w) (neq : ¬ sameNumbers u v) :
    ¬ knowsNumbers K p w := by
  intro know
  have a := know u ⟨hu,au⟩
  have b := know v ⟨hv,av⟩
  apply neq
  unfold sameNumbers at *
  grind

private def compositeAt (w : World) : Prop :=
  ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a*b = observation .pete w

private theorem sameOne (w : World) (h : w.x.val = 1 ∨ w.y.val = 1) :
    w.x.val = 1 ∧ w.y.val = observation .pete w ∨
    w.y.val = 1 ∧ w.x.val = observation .pete w := by
  rcases h with e|e
  · exact Or.inl ⟨e,by simp [observation,e]⟩
  · exact Or.inr ⟨e,by simp [observation,e]⟩

private theorem uniqOne {u w : World}
    (hu : u.x.val = 1 ∨ u.y.val = 1) (hw : w.x.val = 1 ∨ w.y.val = 1)
    (he : observation .pete u = observation .pete w) : sameNumbers u w := by
  have a := sameOne u hu
  have b := sameOne w hw
  rw [he] at a
  simp only [sameNumbers,Subtype.ext_iff]
  grind

private theorem positiveXY (w : World) : 0 < w.x.val ∧ 0 < w.y.val :=
  ⟨w.x.property,w.y.property⟩

private theorem productMoves {K : Set World} {w : World}
    (h : compositeAt w)
    (access : ∀ u, observation .pete u = observation .pete w → u ∈ K) :
    ¬ knowsNumbers K .pete w := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have p : 0 < a*b := Nat.mul_pos (by omega) (by omega)
  have left : observation .pete (pairW a b) = observation .pete w := e
  have right : observation .pete (pairW 1 (a*b)) = observation .pete w := by
    change 1*(a*b) = _
    rw [one_mul,e]
  apply twoWorlds (access _ left) (access _ right) left right
  simp only [sameNumbers,pairW,Subtype.ext_iff]
  omega

private theorem firstLayer (w : World) : w ∈ live 1 ↔ compositeAt w := by
  rw [firstFive 0 (by decide),show nextPlayer 0 = .pete by rfl]
  constructor
  · intro h
    by_contra hc
    have unit (v : World) (e : observation .pete v = observation .pete w) :
        v.x.val = 1 ∨ v.y.val = 1 := by
      have := positiveXY v
      by_contra hn
      exact hc ⟨v.x.val,v.y.val,by omega,by omega,e⟩
    exact h.2 fun v hv => uniqOne (unit v hv.2) (unit w rfl) hv.2
  · exact fun h => ⟨Set.mem_univ _,productMoves h (fun u _ => Set.mem_univ _)⟩

private theorem sumMoves {K : Set World} {w : World} (h : 6 ≤ observation .steve w)
    (access : ∀ a b : ℕ, ∀ ha : 2 ≤ a, ∀ hb : 2 ≤ b, a+b = observation .steve w →
      pairW a b ∈ K) : ¬ knowsNumbers K .steve w := by
  let s := observation .steve w
  have hs : 6 ≤ s := h
  have a := access 2 (s-2) (by omega) (by omega) (by omega)
  have b := access 3 (s-3) (by omega) (by omega) (by omega)
  apply twoWorlds a b
  · change 2+(s-2) = s
    omega
  · change 3+(s-3) = s
    omega
  · simp only [sameNumbers,pairW,Subtype.ext_iff]
    omega

private theorem levelBounds (w : World) :
    (w ∈ live 2 ↔ compositeAt w ∧ 5 ≤ observation .steve w) ∧
    (w ∈ live 3 ↔ compositeAt w ∧ 6 ≤ observation .pete w) ∧
    (w ∈ live 4 ↔ compositeAt w ∧ 6 ≤ observation .steve w) := by
  have atLeast (v) (h : compositeAt v) : 4 ≤ observation .pete v := by
    obtain ⟨a,b,ha,hb,e⟩ := h
    rw [← e]
    exact Nat.mul_le_mul ha hb
  have small (v : World) (c : compositeAt v) (s : observation .steve v < 5) :
      v.x.val = 2 ∧ v.y.val = 2 := by
    have := atLeast v c
    have hp := positiveXY v
    simp only [observation] at *
    rcases hp with ⟨hx,hy⟩
    have x : v.x.val ≤ 3 := by omega
    have y : v.y.val ≤ 3 := by omega
    interval_cases v.x.val <;> interval_cases v.y.val <;> omega
  have two (v) : v ∈ live 2 ↔ compositeAt v ∧ 5 ≤ observation .steve v := by
    rw [firstFive 1 (by decide),show nextPlayer 1 = .steve by rfl,firstLayer]
    constructor
    · rintro ⟨c,no⟩
      refine ⟨c,?_⟩
      by_contra! h
      apply no
      intro u hu
      have a := small v c h
      have b := small u ((firstLayer _).mp hu.1) (hu.2.trans_lt h)
      simp only [sameNumbers,Subtype.ext_iff]
      omega
    · rintro ⟨c,s⟩
      refine ⟨c,?_⟩
      by_cases h : 6 ≤ observation .steve v
      · apply sumMoves h
        intro a b ha hb _
        exact (firstLayer _).mpr ⟨a,b,ha,hb,rfl⟩
      have hv : observation .steve v = 5 := by omega
      exact twoWorlds (u := pairW 1 4) (v := pairW 2 3)
        ((firstLayer _).mpr ⟨2,2,by decide,by decide,rfl⟩)
        ((firstLayer _).mpr ⟨2,3,by decide,by decide,rfl⟩) hv.symm hv.symm
        (by simp only [sameNumbers,pairW,Subtype.ext_iff]; omega)
  have big (v) (h : 6 ≤ observation .pete v) : 5 ≤ observation .steve v := by
    simp only [observation] at *
    by_contra! bad
    have x : v.x.val ≤ 4 := by omega
    have y : v.y.val ≤ 4 := by omega
    interval_cases v.x.val <;> interval_cases v.y.val <;> omega
  have three (v) : v ∈ live 3 ↔ compositeAt v ∧ 6 ≤ observation .pete v := by
    rw [firstFive 2 (by decide),show nextPlayer 2 = .pete by rfl,two]
    constructor
    · rintro ⟨⟨c,s⟩,no⟩
      refine ⟨c,?_⟩
      by_contra! h
      have one (u : World) (hu : 5 ≤ observation .steve u)
          (lt : observation .pete u < 6) : u.x.val = 1 ∨ u.y.val = 1 := by
        have := positiveXY u
        simp only [observation] at *
        by_contra ne
        have hx : 2 ≤ u.x.val := by omega
        have hy : 2 ≤ u.y.val := by omega
        by_cases f : u.x.val = 2
        · rw [f] at lt; omega
        have := Nat.mul_le_mul (by omega : 3 ≤ u.x.val) hy
        omega
      exact no fun u hu => uniqOne (one u ((two u).mp hu.1).2 (hu.2.trans_lt h)) (one v s h) hu.2
    · rintro ⟨c,h⟩
      refine ⟨⟨c,big v h⟩,productMoves c ?_⟩
      intro u hu
      apply (two u).mpr
      exact ⟨by unfold compositeAt; rw [hu]; exact c,big _ (h.trans_eq hu.symm)⟩
  have bound (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : 6 ≤ a+b) : 6 ≤ a*b := by
    by_cases h' : a = 2
    · subst a; omega
    exact Nat.mul_le_mul (by omega : 3 ≤ a) hb
  refine ⟨two w,three w,?_⟩
  rw [firstFive 3 (by decide),show nextPlayer 3 = .steve by rfl,three]
  constructor
  · rintro ⟨⟨c,p⟩,no⟩
    refine ⟨c,?_⟩
    by_contra! s
    have tiny (u) (hu : 6 ≤ observation .pete u) (su : observation .steve u < 6) :
        u.x.val = 2 ∧ u.y.val = 3 ∨ u.x.val = 3 ∧ u.y.val = 2 := by
      have hp := positiveXY u
      simp only [observation] at *
      have x : u.x.val ≤ 4 := by omega
      have y : u.y.val ≤ 4 := by omega
      interval_cases u.x.val <;> interval_cases u.y.val <;> omega
    apply no
    intro u hu
    have a := tiny w p s
    have b := tiny u ((three _).mp hu.1).2 (hu.2.trans_lt s)
    simp only [sameNumbers,Subtype.ext_iff]
    omega
  · rintro ⟨c,s⟩
    have pc : 6 ≤ observation .pete w := by
      obtain ⟨hx,hy⟩ := positiveXY w
      have h4 := atLeast w c
      simp only [observation] at *
      by_cases one : w.x.val = 1 ∨ w.y.val = 1
      · obtain ⟨a,b,ha,hb,eq⟩ := c
        have hz : w.x.val*w.y.val ≥ 5 := by rcases one with e|e <;> simp [e] at * <;> omega
        change a*b = w.x.val*w.y.val at eq
        by_cases f : a = 2
        · subst a; omega
        exact (Nat.mul_le_mul (by omega : 3 ≤ a) hb).trans_eq eq
      exact bound _ _ (by omega) (by omega) s
    refine ⟨⟨c,pc⟩,sumMoves s ?_⟩
    intro a b ha hb h
    exact (three _).mpr ⟨⟨a,b,ha,hb,rfl⟩,bound a b ha hb (s.trans_eq h.symm)⟩

private theorem lostFour (w : World) (h : w ∈ live 4) (bad : w ∉ live 5) :
    observation .pete w ≤ 7 := by
  by_contra! p
  have hc := ((levelBounds w).2.2.mp h).1
  apply bad
  rw [firstFive 4 (by decide),show nextPlayer 4 = .pete by rfl]
  refine ⟨h,productMoves hc ?_⟩
  intro u e
  apply (levelBounds u).2.2.mpr
  refine ⟨by unfold compositeAt; rw [e]; exact hc,?_⟩
  have q := p.trans_eq e.symm
  simp only [observation] at q ⊢
  by_contra! s
  have a : u.x.val ≤ 5 := by omega
  have b : u.y.val ≤ 5 := by omega
  interval_cases u.x.val <;> interval_cases u.y.val <;> omega

private theorem sevenLost : pairW 1 6 ∈ live 4 ∧ pairW 1 6 ∉ live 5 := by
  refine ⟨(levelBounds _).2.2.mpr ⟨⟨2,3,by decide,by decide,rfl⟩,by decide⟩,?_⟩
  rw [firstFive 4 (by decide),show nextPlayer 4 = .pete by rfl]
  intro hx
  apply hx.2
  intro u hu
  have s := ((levelBounds u).2.2.mp hu.1).2
  have e := hu.2
  change u.x.val*u.y.val = 6 at e
  change 6 ≤ u.x.val+u.y.val at s
  apply uniqOne _ (Or.inl rfl) hu.2
  have h := positiveXY u
  by_contra hn
  have ha : 2 ≤ u.x.val := by omega
  have hb : 2 ≤ u.y.val := by omega
  rcases le_total u.x.val 2 with l|l
  · have eq : u.x.val = 2 := by omega
    rw [eq] at e
    omega
  by_cases r : u.y.val = 2
  · rw [r] at e
    omega
  by_cases r' : u.x.val = 2
  · rw [r'] at e
    omega
  have := Nat.mul_le_mul (by omega : 3 ≤ u.x.val) (by omega : 3 ≤ u.y.val)
  omega

private def permanent (w : World) : Prop := ∀ n : ℕ, w ∈ live n

private theorem matching (n : ℕ) {u v : World}
    (hu : claimTruth (stage n) (nextPlayer n) (schedule n).claim u)
    (e : observation (nextPlayer n) v = observation (nextPlayer n) u)
    (hv : u ∈ live n) : claimTruth (stage n) (nextPlayer n) (schedule n).claim v := by
  by_cases h : n < 5
  · simp only [schedule,if_pos h,claimTruth] at *
    intro know
    apply hu
    intro w hw
    have a := know w ⟨hw.1,hw.2.trans e.symm⟩
    have b := know u ⟨hv,e.symm⟩
    unfold sameNumbers at *
    grind
  · simp only [schedule,if_neg h,claimTruth] at *
    cases hprev : (stage n).previous with
    | none => rw [hprev] at hu; exact hu.elim
    | some prev =>
      rw [hprev] at hu
      intro w hw
      exact hu w ⟨hw.1,hw.2.trans e⟩

private theorem related {u v : World} (hu : permanent u) (hv : v ∈ live 4)
    (link : observation .steve v = observation .steve u ∨
      observation .pete v = observation .pete u) : permanent v := by
  have less (a b : ℕ) (h : a ≤ b) (w : World) (hw : w ∈ live b) : w ∈ live a := by
    induction h with
    | refl => exact hw
    | step h ih => exact ih ((updateLive _ _).mp hw).1
  intro n
  induction n with
  | zero => exact Set.mem_univ _
  | succ n ih =>
    by_cases small : n < 4
    · exact less _ 4 small _ hv
    apply (updateLive n v).mpr
    refine ⟨ih,?_⟩
    have split : observation (nextPlayer n) v = observation (nextPlayer n) u ∨
        observation (nextPlayer (n+1)) v = observation (nextPlayer (n+1)) u := by
      by_cases even : n%2 = 0
      · simpa only [nextPlayer,if_pos even,if_neg (show (n+1)%2 ≠ 0 by omega)] using link.symm
      simpa only [nextPlayer,if_neg even,if_pos (show (n+1)%2 = 0 by omega)] using link
    rcases split with h|h
    · exact matching n ((updateLive n u).mp (hu _)).2 h (hu n)
    have later := ((updateLive (n+1) u).mp (hu _)).2
    rw [show (schedule (n+1)).claim = .knewPrevious by simp [schedule,show ¬ n+1 < 5 by omega],
      stage] at later
    exact later v ⟨ih,h⟩

private theorem noPermanent (w : World) : ¬ permanent w := by
  let R := fun s : ℕ => ∃ v, permanent v ∧ observation .steve v = s
  have move {s : ℕ} (h : R s) (a b c d : ℕ)
      (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
      (hs : a+b = s) (ht : 6 ≤ c+d) (eq : a*b = c*d)
      (comp : 2 ≤ a ∧ 2 ≤ b ∨ 2 ≤ c ∧ 2 ≤ d) : R (c+d) := by
    obtain ⟨v,hv,sv⟩ := h
    let x := pairW a b
    let y := pairW c d
    have cx : compositeAt x := by
      rcases comp with h|h
      · exact ⟨a,b,h.1,h.2,rfl⟩
      exact ⟨c,d,h.1,h.2,eq.symm⟩
    have cy : compositeAt y := by
      unfold compositeAt
      change ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ i*j = c*d
      rw [← eq]
      exact cx
    have more : 6 ≤ observation .steve v := ((levelBounds _).2.2.mp (hv 4)).2
    have hx : x ∈ live 4 := (levelBounds x).2.2.mpr ⟨cx,more.trans_eq (sv.trans hs.symm)⟩
    have hy : y ∈ live 4 := (levelBounds y).2.2.mpr ⟨cy,ht⟩
    have px := related hv hx (Or.inl (hs.trans sv.symm))
    exact ⟨y,related px hy (Or.inr eq.symm),rfl⟩
  have seven : ¬ R 7 := by
    rintro ⟨v,hv,sv⟩
    exact sevenLost.2 (related hv sevenLost.1 (Or.inl sv.symm) 5)
  have six : ¬ R 6 := by
    intro h
    have h10 : R 10 := move h 3 3 1 9 (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) rfl (by decide)
    have h8 : R 8 := move h10 2 8 4 4 (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) rfl (by decide)
    exact seven (move h8 2 6 4 3 (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) rfl (by decide))
  have no (s : ℕ) : ¬ R s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro h
      have low : 6 ≤ s := by
        obtain ⟨v,hv,sv⟩ := h
        exact (((levelBounds _).2.2.mp (hv 4)).2).trans_eq sv
      by_cases a : s = 6
      · subst s; exact six h
      by_cases b : s = 7
      · subst s; exact seven h
      by_cases even : s % 2 = 0
      · have go := move h 2 (s-2) 4 ((s-2)/2) (by decide) (by omega) (by decide)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ih _ (by omega) go
      have go := move h 1 (s-1) 2 ((s-1)/2) (by decide) (by omega) (by decide)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ih _ (by omega) go
  exact fun h => no _ ⟨w,h,rfl⟩

private theorem lostFinite (n : ℕ) (hn : 4 ≤ n) : (live n \ live (n+1)).Finite := by
  have bounded (k : ℕ) (hk : 4 ≤ k) : ∃ B : ℕ,
      ∀ v ∈ live k \ live (k+1), v.x.val ≤ B ∧ v.y.val ≤ B := by
    induction k,hk using Nat.le_induction with
    | base =>
      refine ⟨7,fun v hv => ?_⟩
      have q := lostFour v hv.1 hv.2
      change v.x.val*v.y.val ≤ 7 at q
      have h := positiveXY v
      exact ⟨(Nat.le_mul_of_pos_right _ h.2).trans q,(Nat.le_mul_of_pos_left _ h.1).trans q⟩
    | succ k hk ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨B*B + (B+B),fun v hv => ?_⟩
      have no : ¬ claimTruth (stage (k+1)) (nextPlayer (k+1)) (schedule (k+1)).claim v :=
        fun h => hv.2 ((updateLive _ _).mpr ⟨hv.1,h⟩)
      rw [show (schedule (k+1)).claim = .knewPrevious by simp [schedule,show ¬ k+1 < 5 by omega],
        stage] at no
      change ¬ ∀ u, u ∈ infoCell (live k) (nextPlayer (k+1)) v →
        claimTruth (stage k) (nextPlayer k) (schedule k).claim u at no
      push Not at no
      obtain ⟨u,⟨hu,e⟩,bad⟩ := no
      have h := hB u ⟨hu,fun h => bad ((updateLive _ _).mp h).2⟩
      have p := positiveXY v
      cases ht : nextPlayer (k+1) <;> rw [ht] at e
      · simp only [observation] at e
        omega
      change u.x.val*u.y.val = v.x.val*v.y.val at e
      have le := Nat.mul_le_mul h.1 h.2
      have := Nat.le_mul_of_pos_right v.x.val p.2
      have := Nat.le_mul_of_pos_left v.y.val p.1
      omega
  obtain ⟨B,hB⟩ := bounded n hn
  let f := fun w : World => (w.x.val,w.y.val)
  have inj : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
    simp [f] at h
    simp [h]
  exact (((Set.finite_Iic B).prod (Set.finite_Iic B)).preimage inj.injOn).subset
    fun w hw => hB w hw

private def script (n : ℕ) := (List.range n).map schedule

private theorem scriptLen (n : ℕ) : (script n).length = n := by simp [script]

private theorem clean (n : ℕ) : ∀ t ∈ script n, t.claim ≠ .didNotKnowPrevious := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  simp only [schedule]
  split <;> simp

private def play : Protocol := fun xs _ _ prof =>
  if xs.length < 5 then
    match prof.numbers with
    | .knows => .knowsNumbers
    | .doesNotKnow => .doesNotKnowNumbers
  else
    match prof.previous with
    | .knew => .knewPrevious
    | _ => .didNotKnowPrevious

private def alt (n : ℕ) : Turn :=
  ⟨nextPlayer n,if n < 5 then .knowsNumbers else .didNotKnowPrevious⟩

private theorem moveSpec (n : ℕ) (w : World) :
    let r : RunState := ⟨stage n,script n⟩
    let P := claimTruth (stage n) (nextPlayer n) (schedule n).claim w
    (P → protocolTurn play r w = schedule n) ∧
    (¬ P → protocolTurn play r w = alt n) ∧
    (claimTruth (stage n) (nextPlayer n) (alt n).claim w ↔ ¬ P) := by
  classical
  by_cases h : n < 5
  · simp only [protocolTurn,scriptLen,play,knowledgeProfile,schedule,alt,if_pos h,claimTruth]
    split <;> simp_all
  have somePrev : ∃ a b, (stage n).previous = some (a,b) := by
    cases n with
    | zero => omega
    | succ k => rw [stage]; exact ⟨_,_,rfl⟩
  obtain ⟨a,b,e⟩ := somePrev
  simp only [protocolTurn,scriptLen,play,knowledgeProfile,schedule,alt,if_neg h,
    previousStatus,e,claimTruth]
  split <;> simp_all

private theorem replay (n : ℕ) (w : World) (h : w ∈ live n) :
    runAfter play w n = ⟨stage n,script n⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hv,ht⟩ := (updateLive k w).mp h
    rw [runAfter,ih hv,runStep]
    simp only [(moveSpec k w).1 ht]
    rw [stage]
    simp [script,List.range_succ]

theorem OMA.solution : OMA.R_mo_358934_R1.H1 := by
  classical
  refine ⟨play,fun w => ?_⟩
  have ex : ∃ m, w ∉ live m := not_forall.mp (noPermanent w)
  have cut : ∃ n, (∀ k ≤ n, w ∈ live k) ∧ w ∉ live (n+1) := by
    have bad := Nat.find_spec ex
    cases eq : Nat.find ex with
    | zero => rw [eq] at bad; exact (bad (Set.mem_univ _)).elim
    | succ n =>
      rw [eq] at bad
      exact ⟨n,fun k hk => Classical.byContradiction (Nat.find_min ex (show k < Nat.find ex by omega)),bad⟩
  obtain ⟨n,prior,hout⟩ := cut
  have path (k : ℕ) (hk : k ≤ n) := replay k w (prior k hk)
  have ok (k) (hk : k < n) :
      legalTurn play w k ∧ ∀ t ∈ (runAfter play w k).history, t.claim ≠ .didNotKnowPrevious := by
    have ht := ((updateLive k w).mp (prior _ hk)).2
    simp only [legalTurn,path k hk.le,(moveSpec k w).1 ht]
    exact ⟨ht,clean k⟩
  have fail : ¬ claimTruth (stage n) (nextPlayer n) (schedule n).claim w :=
    fun h => hout ((updateLive _ _).mpr ⟨prior _ le_rfl,h⟩)
  have move := (moveSpec n w).2.1 fail
  have yes := (moveSpec n w).2.2.mpr fail
  by_cases early : n < 5
  · refine ⟨n,ok,Or.inl ?_⟩
    simp only [announcesDetermination,path n le_rfl,move]
    exact ⟨clean n,by simp [alt,early],yes⟩
  have post : runAfter play w (n+1) =
      ⟨publicUpdate (stage n) (alt n),script n ++ [alt n]⟩ := by
    simp only [runAfter,path n le_rfl,runStep,move]
  refine ⟨n+1,?_,Or.inr ?_⟩
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|rfl
    · exact ok k l
    simp only [legalTurn,path k le_rfl,move]
    exact ⟨yes,clean k⟩
  simp only [post]
  refine ⟨script n,by rw [scriptLen]; omega,?_,?_,?_,prior _ le_rfl,yes⟩
  · intro i
    have e : (script n)[i] = schedule i.val := by
      have aux (j : ℕ) (hj : j < ((List.range n).map schedule).length) :
          ((List.range n).map schedule)[j] = schedule j := by
        rw [List.getElem_map,List.getElem_range]
      exact aux i.val i.isLt
    rw [e]
    exact ⟨rfl,rfl⟩
  · simp [scriptLen,alt,early]
  · apply (lostFinite n (by omega)).subset
    intro v hv
    exact ⟨hv.1,fun h => (moveSpec n v).2.2.mp hv.2 ((updateLive _ _).mp h).2⟩
