import OMAReductions.R_positional_nash_reachability_games_R3

-- Reduction positional-nash-reachability-games.R3.H4.R1 of step positional-nash-reachability-games.R3.H4
-- Credit: @iKzN

/-!
# Minimal covers by unilateral winning prefixes

For a fixed positional play, a losing player can witness a profitable
deviation by a simple prefix (H1). Only choices at vertices outside the
original orbit, owned by someone else, constrain the completion. Each
prefix thus describes a cylinder in a product of finite action sets.

The reduction produces an irredundant cover by such cylinders. For every
nonempty set of used coordinates U, the number of cylinders meeting U is
strictly greater than the sum over U of the action counts minus one each.
The proof below uses a rational linear map and a partial assignment on
its nonzero rows, a finite-domain version of the Tarsi deficiency argument.

Source: https://doi.org/10.3233/FI-2011-429
Credit: O. Kullmann, Constraint Satisfaction Problems in Clausal Form II
(generalized minimal unsatisfiability and deficiency).
Source: https://github.com/lefttosolve2/open-math-agents/pull/400662
Credit: @luong-anh for the parent reduction.
-/

namespace OMA.R_positional_nash_reachability_games_R3_H4_R1
open Function Finset
open scoped Classical
open OMA.S_positional_nash_reachability_games

def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (f : Fin m → Fin m) (i : Fin k),
    (∀ v, G.E v (f v)) → (∃ ρ, IsDeviation G f i ρ ∧ Wins G i ρ) →
    ∃ (g : Fin m → Fin m) (d : Fin m), (∀ v, G.E v (g v)) ∧
      (∀ v, G.owner v ≠ i → g v = f v) ∧ play G g d.val ∈ G.target i ∧
      (∀ t < d.val, play G g t ∉ G.target i) ∧
      ∀ r s, r < s → s ≤ d.val → play G g r ≠ play G g s

def H2 : Prop :=
  ∀ (m k : ℕ) (G : Game m k), 5 ≤ k →
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let I := Fin k × P × Fin m
    let T := G.target
    let Q := fun (c : I) => c.2.1.val
    let D := fun (c : I) => c.2.2.val
    let L := fun (c : I) t => play G (Q c) t
    let A := fun v => univ.filter (G.E v)
    (∀ R, ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w,
      ∀ Z, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := Z} σ) →
    (∀ i v, v ∉ T i → ∃ σ, IsPositionalNash
      {G with target := fun j => {z | z ∈ T j ∨ (j = i ∧ z = v)}} σ) →
    (∀ v w z, G.E v w → G.E v z → z ≠ w →
      ∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = w ∧ ρ d ∈ T (G.owner v) ∧
        ∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ≠ v) →
    (∀ h, ∃ Y : Set (Fin m), Y.Nonempty ∧ G.start ∉ Y ∧ h ∉ Y ∧ ∀ v ∈ Y, ∃ w ∈ Y, G.E v w) →
    (∀ p : P,
      let V := fun v => ∃ t, play G p.val t = v
      let F := fun (c : I) v => G.owner v ≠ c.1 ∧ ∃ t < D c, L c t = v
      let B := fun c v => F c v ∧ ¬ V v
      let M := fun (g : P) c => ∀ v, B c v → g.val v = Q c v
      ∃ C : Finset I,
        (∀ c ∈ C, ¬ Wins G c.1 (play G p.val) ∧ L c (D c) ∈ T c.1 ∧
          (∀ t < D c, L c t ∉ T c.1) ∧ (∀ r s, r < s → s ≤ D c → L c r ≠ L c s) ∧
          (∀ v, F c v → V v → Q c v = p.val v) ∧
          ∃ v, B c v ∧ v ∉ T c.1 ∧ Q c v ∈ T c.1 ∧ (∃ w, G.E v w ∧ w ∉ T c.1)) ∧
        (∀ g, ∃ c ∈ C, M g c) ∧
        (∀ c ∈ C, ∃ g, ∀ j ∈ C, M g j → j = c) ∧
        (∀ i, ∃ c ∈ C, c.1 ≠ i) ∧
        (∃ v, ¬ V v ∧ ∀ w, G.E v w → ∃ c ∈ C,
          B c v ∧ Q c v = w ∧ v ∉ T c.1 ∧ w ∈ T c.1) ∧
        ∀ U : Finset (Fin m), U.Nonempty → (∀ v ∈ U, ∃ c ∈ C, B c v) →
          (∑ v ∈ U, (A v).card) < U.card + (C.filter (fun c => ∃ v ∈ U, B c v)).card) →
    False

section
variable {V W I : Type}

private theorem no_trade
    (A : V → Finset W) (B : I → V → Prop) (q : I → V → W)
    (legal : ∀ i v, q i v ∈ A v) (C : Finset I)
    (cover : ∀ f : V → W, (∀ v, f v ∈ A v) → ∃ i ∈ C, ∀ v, B i v → f v = q i v)
    (uniqueHit : ∀ i ∈ C, ∃ g : V → W, (∀ v, g v ∈ A v) ∧
      ∀ j ∈ C, (∀ v, B j v → g v = q j v) → j = i)
    (U : Finset V) (used : ∀ v ∈ U, ∃ i ∈ C, B i v)
    (z : (u : U) → (A u.val) → ℚ)
    (balance : ∀ u, ∑ w, z u w = 0)
    (nonneg : ∀ i ∈ C, (∃ v ∈ U, B i v) →
       0 ≤ ∑ u : U, if B i u.val then z u ⟨q i u.val, legal i _⟩ else 0) :
    z = 0 := by
  by_contra nz
  have act : ∃ u w, z u w ≠ 0 := by
    by_contra! h
    exact nz (by funext u w; exact h u w)
  obtain ⟨u0,w0,h0⟩ := act
  obtain ⟨i,hi,bi⟩ := used _ u0.property
  obtain ⟨g,good,only⟩ := uniqueHit i hi
  have pick (u : U) : ∃ w : A u.val, z u w < 0 ∨ ((∀ t, z u t = 0) ∧ w.val = g u.val) := by
    by_cases h : ∃ w, z u w < 0
    · obtain ⟨w,hw⟩ := h
      exact ⟨w,.inl hw⟩
    push Not at h
    exact ⟨⟨g _,good _⟩,.inr ⟨fun t =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp (balance u) t (mem_univ t),rfl⟩⟩
  choose r hr using pick
  let f := fun v => if h : v ∈ U then (r ⟨v,h⟩).val else g v
  have ok (v : V) : f v ∈ A v := by
    unfold f
    split
    · exact (r _).property
    · exact good _
  obtain ⟨j,hj,matchj⟩ := cover f ok
  have entry (u : U) (hu : B j u.val) : (⟨q j u.val, legal j _⟩ : A u.val) = r u := by
    apply Subtype.ext
    have e := (matchj _ hu).symm
    simpa [f,u.property] using e
  have someNeg : ∃ u : U, B j u.val ∧ z u (r u) < 0 := by
    by_contra none
    have all (u : U) (hu : B j u.val) := (hr u).resolve_left (fun hn => none ⟨u,hu,hn⟩)
    have ji := only j hj (by
      intro v hv
      by_cases h : v ∈ U
      · exact (all ⟨v,h⟩ hv).2.symm.trans (congrArg Subtype.val (entry ⟨v,h⟩ hv).symm)
      simpa [f,h] using matchj v hv)
    subst j
    exact h0 ((all u0 bi).1 w0)
  obtain ⟨u,hu,neg⟩ := someNeg
  apply (not_lt.mpr (nonneg j hj ⟨u.val,u.property,hu⟩))
  apply Finset.sum_neg'
  · intro v _
    by_cases hv : B j v.val
    · rw [if_pos hv,entry v hv]
      exact (hr v).elim le_of_lt (fun e => le_of_eq (e.1 _))
    rw [if_neg hv]
  · refine ⟨u,mem_univ _,?_⟩
    rw [if_pos hu,entry u hu]
    exact neg


private theorem spread
    (A : V → Finset W) (B : I → V → Prop) (q : I → V → W)
    (legal : ∀ i v, q i v ∈ A v) (C : Finset I)
    (cover : ∀ f : V → W, (∀ v, f v ∈ A v) → ∃ i ∈ C, ∀ v, B i v → f v = q i v)
    (uniqueHit : ∀ i ∈ C, ∃ g : V → W, (∀ v, g v ∈ A v) ∧
      ∀ j ∈ C, (∀ v, B j v → g v = q j v) → j = i)
    (U : Finset V) (ne : U.Nonempty) (used : ∀ v ∈ U, ∃ i ∈ C, B i v) :
    (∑ v ∈ U, (A v).card) < U.card + (C.filter (fun i => ∃ v ∈ U, B i v)).card := by
  let T := C.filter (fun i => ∃ v ∈ U, B i v)
  let score := fun (z : ((u : U) → (A u.val) → ℚ)) (i : T) =>
    ∑ u : U, if B i.val u.val then z u ⟨q i.val u.val, legal _ _⟩ else 0
  let L : (((u : U) → (A u.val) → ℚ) × ℚ) →ₗ[ℚ] ((U → ℚ) × (T → ℚ)) :=
    { toFun := fun x => (fun u => ∑ w, x.1 u w, fun i => score x.1 i - x.2)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext u
          simp [sum_add_distrib]
        · funext i
          simp only [score, Prod.fst_add, Prod.snd_add, Pi.add_apply]
          rw [show (∑ u : U, if B i.val u.val then
              x.1 u ⟨q i.val u.val, legal _ _⟩ + y.1 u ⟨q i.val u.val, legal _ _⟩ else 0) =
              score x.1 i + score y.1 i by
                unfold score
                rw [← sum_add_distrib]
                apply sum_congr rfl
                intro u _
                split <;> simp]
          unfold score
          ring
      map_smul' := by
        intro r x
        apply Prod.ext
        · funext u
          simp [Finset.mul_sum]
        · funext i
          simp [score,mul_sub,Finset.mul_sum,mul_ite] }
  have zero (x : ((u : U) → (A u.val) → ℚ) × ℚ) (hx : L x = 0) (pos : 0 ≤ x.2) : x = 0 := by
    have row (u : U) : ∑ w, x.1 u w = 0 := congrFun (congrArg Prod.fst hx) u
    have sc (i : T) : score x.1 i = x.2 :=
      sub_eq_zero.mp (congrFun (congrArg Prod.snd hx) i)
    have hz : x.1 = 0 :=
      no_trade A B q legal C cover uniqueHit U used x.1 row
        (fun i h e => le_trans pos (le_of_eq (sc ⟨i,mem_filter.mpr ⟨h,e⟩⟩).symm))
    obtain ⟨v,hv⟩ := ne
    obtain ⟨i,hi,bi⟩ := used v hv
    have s := sc ⟨i,mem_filter.mpr ⟨hi,v,hv,bi⟩⟩
    exact Prod.ext hz (by simpa [score,hz] using s.symm)
  have inj : Function.Injective L := by
    intro x y h
    rcases le_total y.2 x.2 with e | e
    · exact sub_eq_zero.mp (zero (x-y) (by rw [map_sub,h,sub_self]) (sub_nonneg.mpr e))
    exact (sub_eq_zero.mp (zero (y-x) (by rw [map_sub,h,sub_self]) (sub_nonneg.mpr e))).symm
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim : Module.finrank ℚ ((u : U) → (A u.val) → ℚ) = ∑ v ∈ U, (A v).card := by
    rw [Module.finrank_pi_fintype]
    simp_rw [Module.finrank_pi,Fintype.card_coe]
    exact Finset.sum_attach U (fun v => (A v).card)
  rw [Module.finrank_prod, dim, Module.finrank_self, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at bound
  exact bound

end

private theorem trim {I P : Type} [Fintype I] (good : I → Prop) (fits : P → I → Prop)
    (all : ∀ p : P, ∃ i, good i ∧ fits p i) :
    ∃ C : Finset I, (∀ i ∈ C, good i) ∧ (∀ p : P, ∃ i ∈ C, fits p i) ∧
      ∀ i ∈ C, ∃ p : P, ∀ j ∈ C, fits p j → j = i := by
  let Usable := fun C : Finset I => (∀ i ∈ C, good i) ∧ (∀ p : P, ∃ i ∈ C, fits p i)
  let choices := univ.filter Usable
  have ne : choices.Nonempty := by
    refine ⟨univ.filter good, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact fun _ h => (mem_filter.mp h).2
    · intro p
      obtain ⟨i,h,f⟩ := all p
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,f⟩
  obtain ⟨C,hC,small⟩ := exists_min_image choices Finset.card ne
  obtain ⟨ok,cov⟩ := (mem_filter.mp hC).2
  refine ⟨C,ok,cov,?_⟩
  intro i hi
  by_contra! no
  apply (not_lt.mpr (small (C.erase i) ?_)) (card_erase_lt_of_mem hi)
  refine mem_filter.mpr ⟨mem_univ _,fun j h => ok j (mem_of_mem_erase h),?_⟩
  intro p
  obtain ⟨j,hj,hf,diff⟩ := no p
  exact ⟨j,mem_erase.mpr ⟨diff,hj⟩,hf⟩


private theorem avoid_one {m k : ℕ} (G : Game m k)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (sat : ∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ)
    (i : Fin k) (v : Fin m) (miss : v ∉ G.target i) :
    ∃ w, G.E v w ∧ w ∉ G.target i := by
  by_contra! all
  obtain ⟨σ, leg, eq⟩ := sat i v miss
  apply bad
  refine ⟨σ, leg, ?_⟩
  rintro j loss ρ dev ⟨t, hit⟩
  apply eq j _ ρ dev ⟨t, Or.inl hit⟩
  rintro ⟨n, hn⟩
  change play G σ n ∈ G.target j ∨ (j = i ∧ play G σ n = v) at hn
  rcases hn with win | ⟨rfl, e⟩
  · exact loss ⟨n, win⟩
  apply loss
  refine ⟨n+1, ?_⟩
  rw [play, iterate_succ_apply', show σ^[n] G.start = v from e]
  exact all _ (leg _)

private theorem own_avoid {m k : ℕ} (G : Game m k)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (minimal : ∀ R : Fin m → Fin m → Prop,
      ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w,
        ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ)
    (avoid : ∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i)
    (v w : Fin m) (edge : G.E v w) (miss : v ∉ G.target (G.owner v)) :
    w ∉ G.target (G.owner v) := by
  intro hit
  classical
  obtain ⟨z, ez, no⟩ := avoid _ _ miss
  let R := fun x y => G.E x y ∧ (x = v → y = w)
  have h : (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → G.E x y) ∧ ∃ x y, G.E x y ∧ ¬ R x y := by
    refine ⟨?_, fun _ _ e => e.1, v, z, ez, fun e => no ((e.2 rfl).symm ▸ hit)⟩
    intro x
    by_cases xv : x = v
    · subst x
      exact ⟨w, edge, fun _ => rfl⟩
    obtain ⟨y, ey⟩ := G.hasSucc x
    exact ⟨y, ey, fun h => (xv h).elim⟩
  obtain ⟨σ, leg, eq⟩ := minimal R h G.target
  apply bad
  refine ⟨σ, fun x => (leg x).1, ?_⟩
  rintro i loss ρ dev win
  by_cases passes : G.owner v = i ∧ ∃ n, ρ n = v
  · obtain ⟨rfl, hv⟩ := passes
    let n := Nat.find hv
    have hn : ρ n = v := Nat.find_spec hv
    let τ := fun t => if t ≤ n then ρ t else σ^[t - n] v
    have follow (t : ℕ) (ht : n ≤ t) : τ t = σ^[t - n] v := by
      by_cases e : t = n
      · subst t
        simp [τ, hn]
      simp only [τ, if_neg (by omega : ¬ t ≤ n)]
    have ok : τ (n+1) ∈ G.target (G.owner v) := by
      rw [follow (n+1) (by omega), Nat.add_sub_cancel_left, iterate_one, (leg v).2 rfl]
      exact hit
    apply eq _ loss τ _ ⟨n+1, ok⟩
    refine ⟨by simpa [τ] using dev.1, ?_⟩
    intro t
    change R (τ t) (τ (t+1)) ∧ (G.owner (τ t) ≠ G.owner v → τ (t+1) = σ (τ t))
    by_cases ht : t < n
    · rw [show τ t = ρ t from if_pos ht.le, show τ (t+1) = ρ (t+1) from if_pos ht]
      exact ⟨⟨(dev.2 t).1, fun h => (Nat.find_min hv ht h).elim⟩, (dev.2 t).2⟩
    rw [follow _ (by omega : n ≤ t+1), follow t (by omega),
        show t+1-n = (t-n)+1 by omega, iterate_succ_apply']
    exact ⟨leg _, fun _ => rfl⟩
  apply eq _ loss ρ _ win
  refine ⟨dev.1, fun t => ⟨⟨(dev.2 t).1, ?_⟩, (dev.2 t).2⟩⟩
  intro e
  have ne : G.owner (ρ t) ≠ i := by rw [e]; exact fun a => passes ⟨a,t,e⟩
  exact ((dev.2 t).2 ne).trans ((leg _).2 e)

private theorem same_orbit {m k : ℕ} (G : Game m k) (p f : Fin m → Fin m)
    (agree : ∀ t, f (play G p t) = p (play G p t)) : play G f = play G p := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [play, iterate_succ_apply'] at ih ⊢
    rw [ih]
    exact agree t

theorem main : H1 → H2 → OMA.R_positional_nash_reachability_games_R3.H4 := by
  intro simple finish m k G hk P V _N _F bad minimal sat _conflict escape _branch _closed cycles
  classical
  have avoid := avoid_one G bad sat
  have own := own_avoid G bad minimal avoid
  apply finish m k G hk minimal sat escape cycles
  intro p
  let I := Fin k × P × Fin m
  let Q := fun (c : I) => c.2.1.val
  let D := fun (c : I) => c.2.2.val
  let L := fun (c : I) t => play G (Q c) t
  let F := fun (c : I) v => G.owner v ≠ c.1 ∧ ∃ t < D c, L c t = v
  let B := fun c v => F c v ∧ ¬ V p v
  let M := fun (g : P) c => ∀ v, B c v → g.val v = Q c v
  let Good := fun (c : I) =>
    ¬ Wins G c.1 (play G p.val) ∧ L c (D c) ∈ G.target c.1 ∧
    (∀ t < D c, L c t ∉ G.target c.1) ∧
    (∀ r s, r < s → s ≤ D c → L c r ≠ L c s) ∧
    (∀ v, F c v → V p v → Q c v = p.val v) ∧
    ∃ v, B c v ∧ v ∉ G.target c.1 ∧ Q c v ∈ G.target c.1 ∧
      (∃ w, G.E v w ∧ w ∉ G.target c.1)
  have covers (g : P) : ∃ c, Good c ∧ M g c := by
    let f := fun v => if V p v then p.val v else g.val v
    have leg (v) : G.E v (f v) := by
      unfold f
      split
      · exact p.property _
      · exact g.property _
    have eq := same_orbit G p.val f (fun t => if_pos (show V p _ from ⟨t,rfl⟩))
    obtain ⟨i,loss,dev⟩ : ∃ i, ¬ Wins G i (play G f) ∧
        ∃ ρ, IsDeviation G f i ρ ∧ Wins G i ρ := by
      by_contra no
      exact bad ⟨f,leg,fun i h ρ hρ win => no ⟨i,h,ρ,hρ,win⟩⟩
    rw [eq] at loss
    obtain ⟨q,d,lq,same,win,first,inj⟩ := simple m k G f i leg dev
    let c : I := (i,⟨q,lq⟩,d)
    have forced (v) (mark : F c v) (hv : V p v) : q v = p.val v :=
      (same v mark.1).trans (if_pos hv)
    refine ⟨c,⟨loss,win,first,inj,forced,?_⟩,?_⟩
    · have dp : 0 < d.val := by
        by_contra! h
        rw [show d.val = 0 by omega] at win
        exact loss ⟨0,win⟩
      let s := d.val - 1
      have ds : s + 1 = d.val := by unfold s; omega
      let v := play G q s
      have no : v ∉ G.target i := first s (by omega)
      have yes : q v ∈ G.target i := by
        rw [← ds,play,iterate_succ_apply'] at win
        exact win
      have notMine : G.owner v ≠ i := by
        intro e
        have h := own v _ (lq v)
        rw [e] at h
        exact h no yes
      have mark : F c v := ⟨notMine,s,show s < d.val by omega,rfl⟩
      refine ⟨v,⟨mark,?_⟩,no,yes,avoid i v no⟩
      intro hv
      have e := forced v mark hv
      obtain ⟨t,ht⟩ := hv
      apply loss
      refine ⟨t+1,?_⟩
      rw [play,iterate_succ_apply',show p.val^[t] G.start = v from ht,← e]
      exact yes
    · intro v h
      exact (show q v = g.val v from (same v h.1.1).trans (if_neg h.2)).symm
  obtain ⟨C,ok,cover,uniq⟩ := trim Good M covers
  refine ⟨C,ok,cover,uniq,?_,?_,?_⟩
  · intro i
    have pick (v) : ∃ w, G.E v w ∧ (v ∉ G.target i → w ∉ G.target i) := by
      by_cases h : v ∉ G.target i
      · obtain ⟨w,e,s⟩ := avoid _ _ h
        exact ⟨w,e,fun _ => s⟩
      exact ⟨_,p.property v,fun miss => (h miss).elim⟩
    choose g leg protect using pick
    obtain ⟨c,hc,hit⟩ := cover ⟨g,leg⟩
    refine ⟨c,hc,?_⟩
    intro e
    obtain ⟨v,hv,miss,yes,_⟩ := (ok _ hc).2.2.2.2.2
    rw [e] at miss yes
    have eq : g v = Q c v := hit v hv
    exact protect v miss (eq.symm ▸ yes)
  · by_contra! h
    have pick (v) : ∃ w, G.E v w ∧ ∀ c ∈ C, B c v → Q c v = w → v ∉ G.target c.1 →
        w ∉ G.target c.1 := by
      by_cases a : V p v
      · exact ⟨_,p.property v,fun _ _ b => (b.2 a).elim⟩
      obtain ⟨w,ew,hw⟩ := h v (fun t e => a ⟨t,e⟩)
      exact ⟨w,ew,fun c hc b => hw c hc ⟨b.1,fun t e => b.2 ⟨t,e⟩⟩⟩
    choose g leg protect using pick
    obtain ⟨c,hc,hit⟩ := cover ⟨g,leg⟩
    obtain ⟨v,hv,miss,yes,_⟩ := (ok _ hc).2.2.2.2.2
    have eq : g v = Q c v := hit v hv
    exact protect v c hc hv eq.symm miss (eq.symm ▸ yes)
  · intro U ne used
    let A := fun v => univ.filter (G.E v)
    have mem (v w) : w ∈ A v ↔ G.E v w := by simp [A]
    refine lt_of_lt_of_eq (spread A B Q (fun c v => (mem v _).mpr (c.2.1.property v)) C ?_ ?_ U ne used) ?_
    · exact fun f h => cover ⟨f,fun v => (mem v _).mp (h v)⟩
    · intro c hc
      obtain ⟨g,alone⟩ := uniq c hc
      exact ⟨g.val,fun v => (mem v _).mpr (g.property v),alone⟩
    · apply congrArg (fun s : Finset I => U.card + s.card)
      ext c
      simp only [mem_filter]
      rfl

end OMA.R_positional_nash_reachability_games_R3_H4_R1
