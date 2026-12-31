import OMAReductions.R_path_query_determinacy_union_views_R1

-- Solution to path-query-determinacy-union-views.R1.H1
-- Credit: @HenryHe520
-- The signed delays in Francis, ICDT 2015, section 4 motivate
-- the polynomial bound. Only one entry of the table needs to
-- stabilize over a longer interval. Excursions using minima and
-- maxima carry its periodicity to every pair of phases.
-- The lemmas circle_iff and small_witness give the bounded search
-- used by primrec_divisor. The normal form uses minimal_family,
-- active_width, strict_limits, connected_forces and strip_gap.
-- The original decidability problem also requires step H2.

open OMA.S_path_query_determinacy_union_views
namespace OMA.R_path_query_determinacy_union_views_R1

lemma no_detour_force {Ss : List (List ℕ)} {k : ℕ}
    (hk : 1 ≤ k) (h : (¬ ∃ (f : ℕ → Bool) (p : ℕ → ℕ → Prop), f 0 ≠ f k ∧ p 0 0 ∧
      (∀ i n, i < k → p i n → p (i+1) (n+1)) ∧
      (∀ S ∈ Ss, ∀ i l, i+l ≤ k → l ∈ S → f i ≠ f (i+l) →
        ∃ r ∈ S, ∀ n, p i n → p (i+l) (n+r) ∧ n+r ≠ i+l))) :
    ∃ S ∈ Ss, ∃ l ∈ S, l ≤ k ∧ ∀ r ∈ S, r = l := by
  by_contra hs
  refine h ⟨fun i => decide (i = 0), fun i n => i = 0 → n = 0,
    by simp [show k ≠ 0 by omega], fun _ => rfl, by intros; omega, ?_⟩
  intro S hS i l hl hmem hf
  have hi : i = 0 := by
    by_contra hi
    simp [hi] at hf
  subst i
  have hx : ¬ ∀ r ∈ S, r = l := fun e => hs ⟨S,hS,l,hmem,by omega,e⟩
  push Not at hx
  obtain ⟨r,hr,hne⟩ := hx
  have hpos : l ≠ 0 := by intro he; simp [he] at hf
  exact ⟨r,hr,fun n hn => by have := hn rfl; omega⟩

lemma cut_by_singletons {Ss : List (List ℕ)} {k : ℕ}
    (R : Bool → SetRel ℕ ℕ)
    (h : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (ht : 0 ∈ (R true).preimage^[k] {1}) (hf : 0 ∉ (R false).preimage^[k] {1}) :
    (∃ g : ℕ → Bool, g 0 ≠ g k ∧
      ∀ S ∈ Ss, ∀ l ∈ S, (∀ r ∈ S, r = l) → ∀ i, i+l ≤ k → g i = g (i+l)) := by
  classical
  let A := (R true).preimage
  let B := (R false).preimage
  let q := fun i : ℕ => 0 ∈ A^[i] (B^[k-i] {1})
  have h0 : ¬q 0 := by simpa [q,B] using hf
  have hh : q k := by simpa [q,A] using ht
  refine ⟨fun i => decide (q i), by simp [h0,hh], ?_⟩
  intro S hS l hl hall i hi
  have he : A^[l] = B^[l] := by
    funext a
    ext x
    rw [pre_iter, pre_iter]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    constructor
    · intro hw
      obtain ⟨r,hr,ht'⟩ := (h S hS x y).1 ⟨l,hl,hw⟩
      rwa [hall r hr] at ht'
    · intro hw
      obtain ⟨r,hr,ht'⟩ := (h S hS x y).2 ⟨l,hl,hw⟩
      rwa [hall r hr] at ht'
  have hx : q i = q (i+l) := by
    unfold q
    rw [show k-i = l + (k-(i+l)) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, he]
  simp only [hx]


/- A labelled path using a common extra edge may be recoloured.
The preorder P allows a displacement to be moved to either end of an
ordinary step. A common extra edge absorbs such a displacement. -/
lemma recolour {X : Type} (P Z A B : SetRel X X)
    (refl : ∀ x, (x,x) ∈ P)
    (lz : P.comp Z ⊆ Z) (rz : Z.comp P ⊆ Z)
    (la : P.comp A ⊆ B.comp P) (ra : A.comp P ⊆ P.comp B)
    (n : ℕ) (x y : X) (h : x ∈ (A ∪ Z : SetRel X X).preimage^[n] {y}) :
    x ∈ A.preimage^[n] {y} ∨
      ∀ u v, (u,x) ∈ P → (y,v) ∈ P → u ∈ (B ∪ Z : SetRel X X).preimage^[n] {v} := by
  let F : SetRel X X := A ∪ Z
  let G : SetRel X X := B ∪ Z
  have pushThrough (m : ℕ) (a b c : X) (hw : a ∈ F.preimage^[m] {b}) (hp : (b,c) ∈ P) :
      ∃ a', (a,a') ∈ P ∧ a' ∈ G.preimage^[m] {c} := by
    induction m generalizing a with
    | zero =>
      obtain rfl : a = b := hw
      exact ⟨c, hp, Set.mem_singleton _⟩
    | succ m ih =>
      obtain ⟨z, he, hh⟩ := (unroll_one F m a b).1 hw
      obtain ⟨z', hz, hd⟩ := ih z hh
      rcases he with ha | ha
      · obtain ⟨a',h₁,h₂⟩ := SetRel.mem_comp.mp (ra (SetRel.mem_comp.mpr ⟨z, ha, hz⟩))
        exact ⟨a', h₁, (unroll_one G _ _ _).2 ⟨z', Or.inl h₂, hd⟩⟩
      · exact ⟨a, refl a, (unroll_one G _ _ _).2
          ⟨z', Or.inr (rz (SetRel.mem_comp.mpr ⟨z,ha,hz⟩)), hd⟩⟩
  induction n generalizing x with
  | zero => exact Or.inl h
  | succ n ih =>
    obtain ⟨z,he,hh⟩ := (unroll_one F _ _ _).1 h
    rcases he with ha | ha
    · rcases ih z hh with hs | hs
      · exact Or.inl ((unroll_one A _ _ _).2 ⟨z, ha, hs⟩)
      · right
        intro u v hu hv
        obtain ⟨z',h₁,h₂⟩ := SetRel.mem_comp.mp (la (SetRel.mem_comp.mpr ⟨x,hu,ha⟩))
        exact (unroll_one G _ _ _).2 ⟨z', Or.inl h₁, hs z' v h₂ hv⟩
    · right
      intro u v hu hv
      obtain ⟨z',hz,hd⟩ := pushThrough n z y v hh hv
      have he' := lz (SetRel.mem_comp.mpr ⟨x,hu,ha⟩)
      exact (unroll_one G _ _ _).2 ⟨z', Or.inr (rz (SetRel.mem_comp.mpr ⟨z,he',hz⟩)), hd⟩


/- Realize weighted common transitions by ordinary unit edges.
The extra coordinate is a countdown. The two colours may disagree
on ordinary paths but every discrepancy must have a common alternative. -/
set_option maxHeartbeats 1500000 in
lemma weighted_alt {X : Type} [Finite X] {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l)
    (P : SetRel X X) (A : Bool → SetRel X X) (T : ℕ → SetRel X X)
    (refl : ∀ x, (x,x) ∈ P) (tran : P.comp P ⊆ P)
    (lz : ∀ r, P.comp (T r) ⊆ T r) (rz : ∀ r, (T r).comp P ⊆ T r)
    (la : ∀ d e, P.comp (A d) ⊆ (A e).comp P)
    (ra : ∀ d e, (A d).comp P ⊆ P.comp (A e))
    (agree : ∀ d e, ∀ S ∈ Ss, ∀ n ∈ S, ∀ x y, x ∈ (A d).preimage^[n] {y} →
      ∃ r ∈ S, x ∈ (A e).preimage^[r] {y} ∨ (x,y) ∈ T r)
    (s t : X) (ht : s ∈ (A true).preimage^[k] {t})
    (p : ℕ → X → Prop) (h0 : p 0 s) (hno : ¬ p k t)
    (step : ∀ n x y, p n x → (x,y) ∈ A false → p (n+1) y)
    (jump : ∀ n r x y, p n x → (x,y) ∈ T r → p (n+r) y) :
    ¬ Determines Ss k := by
  obtain ⟨M,hm⟩ := fits_above Ss k
  let Y := X × Fin (M+1)
  let O : SetRel Y Y := {z | (z.1.1,z.2.1) ∈ P ∧ z.1.2 = z.2.2}
  let U : Bool → SetRel Y Y := fun d =>
    {z | (z.1.1,z.2.1) ∈ A d ∧ z.1.2.val = 0 ∧ z.2.2.val = 0}
  let Z : SetRel Y Y := {z |
    (z.1.2.val = 0 ∧ (z.1.1,z.2.1) ∈ T (z.2.2.val+1)) ∨
    (z.1.2.val = z.2.2.val + 1 ∧ (z.1.1,z.2.1) ∈ P)}
  let G : Bool → SetRel Y Y := fun d => U d ∪ Z
  have hr (x : Y) : (x,x) ∈ O := ⟨refl x.1, rfl⟩
  have hl : O.comp Z ⊆ Z := by
    rintro ⟨⟨x,a⟩,⟨y,b⟩⟩ h
    obtain ⟨⟨v,c⟩,hv,hz⟩ := SetRel.mem_comp.mp h
    obtain ⟨ho,rfl⟩ : (x,v) ∈ P ∧ a = c := hv
    rcases hz with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨h1, lz _ (SetRel.mem_comp.mpr ⟨v,ho,h2⟩)⟩
    · exact Or.inr ⟨h1, tran (SetRel.mem_comp.mpr ⟨v,ho,h2⟩)⟩
  have hh : Z.comp O ⊆ Z := by
    rintro ⟨⟨x,a⟩,⟨y,b⟩⟩ h
    obtain ⟨⟨v,c⟩,hz,hv⟩ := SetRel.mem_comp.mp h
    obtain ⟨ho,rfl⟩ : (v,y) ∈ P ∧ c = b := hv
    rcases hz with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨h1, rz _ (SetRel.mem_comp.mpr ⟨v,h2,ho⟩)⟩
    · exact Or.inr ⟨h1, tran (SetRel.mem_comp.mpr ⟨v,h2,ho⟩)⟩
  have hla (d e : Bool) : O.comp (U d) ⊆ (U e).comp O := by
    rintro ⟨⟨x,a⟩,⟨y,b⟩⟩ h
    obtain ⟨⟨v,c⟩,hv,ht'⟩ := SetRel.mem_comp.mp h
    obtain ⟨ho,rfl⟩ : (x,v) ∈ P ∧ a = c := hv
    obtain ⟨ha,h1,h2⟩ := ht'
    obtain ⟨w,hw,hw'⟩ := SetRel.mem_comp.mp (la d e (SetRel.mem_comp.mpr ⟨v,ho,ha⟩))
    exact SetRel.mem_comp.mpr ⟨(w,b), ⟨hw,h1,h2⟩, hw',rfl⟩
  have hra (d e : Bool) : (U d).comp O ⊆ O.comp (U e) := by
    rintro ⟨⟨x,a⟩,⟨y,b⟩⟩ h
    obtain ⟨⟨v,c⟩,ht',hv⟩ := SetRel.mem_comp.mp h
    obtain ⟨ho,rfl⟩ : (v,y) ∈ P ∧ c = b := hv
    obtain ⟨ha,h1,h2⟩ := ht'
    obtain ⟨w,hw,hw'⟩ := SetRel.mem_comp.mp (ra d e (SetRel.mem_comp.mpr ⟨v,ha,ho⟩))
    exact SetRel.mem_comp.mpr ⟨(w,a), ⟨hw,rfl⟩, hw',h1,h2⟩
  have lift (d : Bool) (n : ℕ) (x y : X) (h : x ∈ (A d).preimage^[n] {y}) :
      (x,0) ∈ (G d).preimage^[n] {(y,0)} := by
    induction n generalizing x with
    | zero =>
      obtain rfl : x = y := h
      exact Set.mem_singleton _
    | succ n ih =>
      obtain ⟨z,he,hw⟩ := (unroll_one _ _ _ _).1 h
      exact (unroll_one _ _ _ _).2 ⟨(z,0),Or.inl ⟨he,rfl,rfl⟩,ih _ hw⟩
  have lower (d : Bool) (n : ℕ) (x y : Y) (hn : 1 ≤ n)
      (h : x ∈ (U d).preimage^[n] {y}) :
      x.2 = 0 ∧ y.2 = 0 ∧ x.1 ∈ (A d).preimage^[n] {y.1} := by
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      obtain ⟨z,⟨ha,hx,hz⟩,hw⟩ := (unroll_one _ _ _ _).1 h
      refine ⟨Fin.ext hx, ?_⟩
      by_cases hu : n = 0
      · subst n
        obtain rfl : z = y := hw
        exact ⟨Fin.ext hz,(unroll_one _ _ _ _).2 ⟨z.1, ha, Set.mem_singleton _⟩⟩
      · obtain ⟨_,hy,hh'⟩ := ih z (by omega) hw
        exact ⟨hy,(unroll_one _ _ _ _).2 ⟨z.1,ha,hh'⟩⟩
  have down (d : Bool) (x : X) (n : ℕ) (hn : n < M+1) :
      (x,⟨n,hn⟩) ∈ (G d).preimage^[n] {(x,0)} := by
    induction n with
    | zero => exact Set.mem_singleton _
    | succ n ih =>
      exact (unroll_one _ _ _ _).2
        ⟨(x,⟨n, by omega⟩), Or.inr (Or.inr ⟨rfl,refl x⟩), ih (by omega)⟩
  have compare (d e : Bool) (S : List ℕ) (hS : S ∈ Ss) (x y : Y) :
      (∃ n ∈ S, x ∈ (G d).preimage^[n] {y}) →
      ∃ n ∈ S, x ∈ (G e).preimage^[n] {y} := by
    rintro ⟨n,hn,h⟩
    rcases recolour O Z (U d) (U e) hr hl hh (hla d e) (hra d e) n x y h with hw | hw
    · obtain ⟨hx,hy,hw'⟩ := lower d n x y (hp _ hS _ hn) hw
      obtain ⟨x,a⟩ := x
      obtain ⟨y,b⟩ := y
      change a = 0 at hx
      change b = 0 at hy
      subst a
      subst b
      obtain ⟨r,hr',hr''⟩ := agree d e S hS n hn x y hw'
      rcases hr'' with h' | hr''
      · exact ⟨r,hr',lift e r x y h'⟩
      · have hb := (hm M le_rfl).2.2 S hS r hr'
        have hp' := hp S hS r hr'
        cases r with
        | zero => omega
        | succ r =>
          exact ⟨r+1,hr',(unroll_one _ _ _ _).2 ⟨(y,⟨r,by omega⟩),
            Or.inr (Or.inl ⟨rfl,hr''⟩), down e y r (by omega)⟩⟩
    · exact ⟨n,hn,hw x y (hr _) (hr _)⟩
  apply neg_on_finite (G true) (G false) (s,0) (t,0) _
    (lift true k s t ht)
  · let ok := fun (n : ℕ) (x : Y) =>
      if x.2.val = 0 then p n x.1 else ∀ u, (x.1,u) ∈ P → p (n+x.2.val) u
    have adv (n : ℕ) (x y : Y) (h : ok n x) (he : (x,y) ∈ G false) : ok (n+1) y := by
      unfold ok at h ⊢
      rcases he with ⟨ha,hx,hy⟩ | ⟨hx,ha⟩ | ⟨hx,ha⟩
      · change x.2.val = 0 at hx
        change y.2.val = 0 at hy
        rw [if_pos hx] at h
        rw [if_pos hy]
        exact step n _ _ h ha
      · change x.2.val = 0 at hx
        rw [if_pos hx] at h
        split
        · rename_i hy
          simpa only [hy] using (jump n (y.2.val+1) x.1 y.1 h ha)
        · intro u hu
          rw [show n+1+y.2.val = n+(y.2.val+1) by omega]
          exact jump _ _ _ _ h (rz _ (SetRel.mem_comp.mpr ⟨y.1,ha,hu⟩))
      · change x.2.val = y.2.val + 1 at hx
        rw [if_neg (show x.2.val ≠ 0 by omega)] at h
        split
        · rename_i hy
          simpa only [hx,hy] using h y.1 ha
        · intro u hu
          rw [show n+1+y.2.val = n+x.2.val by omega]
          exact h u (tran (SetRel.mem_comp.mpr ⟨y.1,ha,hu⟩))
    have inv (l n : ℕ) (x : Y) (h : ok n x)
        (hw : x ∈ (G false).preimage^[l] {(t,0)}) : ok (n+l) (t,0) := by
      induction l generalizing n x with
      | zero =>
        obtain rfl : x = (t,0) := hw
        exact h
      | succ l ih =>
        obtain ⟨z,he,hz⟩ := (unroll_one _ _ _ _).1 hw
        rw [show n+l.succ = n+1+l by omega]
        exact ih _ _ (adv _ _ _ h he) hz
    intro hw
    have hu := inv k 0 (s,0) (by simpa [ok] using h0) hw
    exact hno (by simpa [ok] using hu)
  · intro S hS x y
    exact ⟨compare true false S hS x y, compare false true S hS x y⟩


lemma weighted {X : Type} [Finite X] {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l)
    (P : SetRel X X) (A : Bool → SetRel X X) (T : ℕ → SetRel X X)
    (refl : ∀ x, (x,x) ∈ P) (tran : P.comp P ⊆ P)
    (lz : ∀ r, P.comp (T r) ⊆ T r) (rz : ∀ r, (T r).comp P ⊆ T r)
    (la : ∀ d e, P.comp (A d) ⊆ (A e).comp P)
    (ra : ∀ d e, (A d).comp P ⊆ P.comp (A e))
    (agree : ∀ d e, ∀ S ∈ Ss, ∀ n ∈ S, ∀ x y, x ∈ (A d).preimage^[n] {y} →
      x ∈ (A e).preimage^[n] {y} ∨ ∃ r ∈ S, (x,y) ∈ T r)
    (s t : X) (ht : s ∈ (A true).preimage^[k] {t})
    (p : ℕ → X → Prop) (h0 : p 0 s) (hno : ¬ p k t)
    (step : ∀ n x y, p n x → (x,y) ∈ A false → p (n+1) y)
    (jump : ∀ n r x y, p n x → (x,y) ∈ T r → p (n+r) y) :
    ¬ Determines Ss k := by
  refine weighted_alt hp P A T refl tran lz rz la ra ?_ s t ht p h0 hno step jump
  intro d e S hS n hn x y h
  rcases agree d e S hS n hn x y h with h' | ⟨r,hr',hr''⟩
  · exact ⟨n,hn,Or.inl h'⟩
  · exact ⟨r,hr',Or.inr hr''⟩


/- At stage i an ordinary edge of colour d permits any height increase
up to g(d,i+1) - g(d,i). Thus the reachable heights form an interval. -/
lemma height_path {k H : ℕ} (g : Bool → ℕ → ℕ) (mono : ∀ d, Monotone (g d)) :
    let A : Bool → SetRel (Fin (k+1) × Fin (H+1)) (Fin (k+1) × Fin (H+1)) :=
      fun d => {z | z.1.1.val+1 = z.2.1.val ∧ z.1.2.val ≤ z.2.2.val ∧
        z.2.2.val + g d z.1.1.val ≤ z.1.2.val + g d z.2.1.val}
    ∀ (d : Bool) (n : ℕ) (x y : Fin (k+1) × Fin (H+1)),
      x ∈ (A d).preimage^[n] {y} ↔ x.1.val+n = y.1.val ∧ x.2.val ≤ y.2.val ∧
        y.2.val + g d x.1.val ≤ x.2.val + g d y.1.val := by
  intro A d n
  induction n with
  | zero =>
    intro x y
    change x = y ↔ _
    constructor
    · rintro rfl
      exact ⟨rfl,le_rfl,le_rfl⟩
    · rintro ⟨he,h,h'⟩
      rw [show y.1.val = x.1.val by omega] at h'
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  | succ n ih =>
    intro x y
    rw [unroll_one]
    constructor
    · rintro ⟨z,he,hw⟩
      change x.1.val+1 = z.1.val ∧ x.2.val ≤ z.2.val ∧
        z.2.val + g d x.1.val ≤ x.2.val + g d z.1.val at he
      have := (ih _ _).1 hw
      omega
    · rintro ⟨he,h,h'⟩
      have h₁ := mono d (show x.1.val ≤ x.1.val+1 by omega)
      have h₂ := mono d (show x.1.val+1 ≤ y.1.val by omega)
      let u := min y.2.val (x.2.val + g d (x.1.val+1) - g d x.1.val)
      let z : Fin (k+1) × Fin (H+1) :=
        (⟨x.1.val+1,by omega⟩, ⟨u, by unfold u; omega⟩)
      have hz : z.1.val = x.1.val+1 := rfl
      have hu : z.2.val = min y.2.val (x.2.val + g d (x.1.val+1) - g d x.1.val) := rfl
      refine ⟨z, ?_, (ih _ _).2 ?_⟩
      · change x.1.val+1 = z.1.val ∧ x.2.val ≤ z.2.val ∧
          z.2.val + g d x.1.val ≤ x.2.val + g d z.1.val
        rw [hz]
        omega
      · rw [hz]
        omega

/- A finite obstruction using positions, heights and arrival times.
p i n bounds from below the height at position i after n units of
time if a common transition has been used. The choice of alternative
length is allowed to depend on both the position and the height. -/
set_option maxHeartbeats 1200000 in
lemma height_obstruction {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l)
    (g : Bool → ℕ → ℕ) (H : ℕ) (p : ℕ → ℕ → ℕ)
    (zero : ∀ d, g d 0 = 0) (mono : ∀ d, Monotone (g d))
    (high : H ≤ g true k) (low : g false k < H)
    (cost : H < p k k) (move : ∀ i n, i < k → p (i+1) (n+1) ≤ p i n)
    (choice : ∀ S ∈ Ss, ∀ i l, i+l ≤ k → l ∈ S →
      let a := g true (i+l) - g true i
      let b := g false (i+l) - g false i
      a ≠ b → ∀ h, h + min a b < H →
      ∃ r ∈ S, ∀ n, n = i ∨ p i n ≤ h → p (i+l) (n+r) ≤ h + min a b + 1) :
    ¬ Determines Ss k := by
  let X := Fin (k+1) × Fin (H+1)
  let P : SetRel X X := {z | z.1.1.val = z.2.1.val ∧ z.1.2.val ≤ z.2.2.val}
  let A : Bool → SetRel (Fin (k+1) × Fin (H+1)) (Fin (k+1) × Fin (H+1)) :=
    fun d => {z | z.1.1.val+1 = z.2.1.val ∧ z.1.2.val ≤ z.2.2.val ∧
      z.2.2.val + g d z.1.1.val ≤ z.1.2.val + g d z.2.1.val}
  let ok := fun (n : ℕ) (x : X) =>
    (n = x.1.val ∧ x.2.val ≤ g false x.1.val) ∨ p x.1.val n ≤ x.2.val
  let T : ℕ → SetRel X X := fun r => {z |
    ∀ u v, (u,z.1) ∈ P → (z.2,v) ∈ P → ∀ n, ok n u → ok (n+r) v}
  have w (d : Bool) (n : ℕ) (x y : X) :
      x ∈ (A d).preimage^[n] {y} ↔ x.1.val+n = y.1.val ∧ x.2.val ≤ y.2.val ∧
        y.2.val + g d x.1.val ≤ x.2.val + g d y.1.val :=
    height_path g mono d n x y
  let s : X := (0,0)
  let t : X := (Fin.last k, Fin.last H)
  have ref (x : X) : (x,x) ∈ P := ⟨rfl,le_rfl⟩
  have trans : P.comp P ⊆ P := by
    rintro ⟨u,v⟩ h
    obtain ⟨x,⟨h₁,h₂⟩,h₃,h₄⟩ := SetRel.mem_comp.mp h
    exact ⟨h₁.trans h₃,h₂.trans h₄⟩
  have left (r : ℕ) : P.comp (T r) ⊆ T r := by
    rintro ⟨x,y⟩ hh
    obtain ⟨z,hx,hz⟩ := SetRel.mem_comp.mp hh
    exact fun u v hu hv => hz u v (trans (SetRel.mem_comp.mpr ⟨x,hu,hx⟩)) hv
  have right (r : ℕ) : (T r).comp P ⊆ T r := by
    rintro ⟨x,y⟩ hh
    obtain ⟨z,hx,hz⟩ := SetRel.mem_comp.mp hh
    exact fun u v hu hv => hx u v hu (trans (SetRel.mem_comp.mpr ⟨y,hz,hv⟩))
  have la (d e : Bool) : P.comp (A d) ⊆ (A e).comp P := by
    rintro ⟨x,y⟩ hh
    obtain ⟨z,hx,hz⟩ := SetRel.mem_comp.mp hh
    change x.1.val = z.1.val ∧ x.2.val ≤ z.2.val at hx
    have hy := (w d 1 z y).1 ((unroll_one _ _ _ _).2 ⟨y,hz,Set.mem_singleton _⟩)
    have hi := mono e (show x.1.val ≤ y.1.val by omega)
    exact SetRel.mem_comp.mpr ⟨(y.1,x.2), ⟨hx.1 ▸ hy.1,le_rfl,Nat.add_le_add_left hi _⟩,
      rfl,hx.2.trans hy.2.1⟩
  have ra (d e : Bool) : (A d).comp P ⊆ P.comp (A e) := by
    rintro ⟨x,y⟩ hh
    obtain ⟨z,hz,hy⟩ := SetRel.mem_comp.mp hh
    change z.1.val = y.1.val ∧ z.2.val ≤ y.2.val at hy
    have hx := (w d 1 x z).1 ((unroll_one _ _ _ _).2 ⟨z,hz,Set.mem_singleton _⟩)
    have hi := mono e (show x.1.val ≤ y.1.val by omega)
    exact SetRel.mem_comp.mpr ⟨(x.1,y.2), ⟨rfl,hx.2.1.trans hy.2⟩,
      hx.1.trans hy.1,le_rfl,Nat.add_le_add_left hi _⟩
  have agree (d e : Bool) (S : List ℕ) (hS : S ∈ Ss)
      (l : ℕ) (hl : l ∈ S) (x y : X) (h : x ∈ (A d).preimage^[l] {y}) :
      x ∈ (A e).preimage^[l] {y} ∨ ∃ r ∈ S, (x,y) ∈ T r := by
    obtain ⟨hi,hx,hd⟩ := (w d l x y).1 h
    rw [w]
    by_cases he : y.2.val + g e x.1.val ≤ x.2.val + g e y.1.val
    · exact Or.inl ⟨hi,hx,he⟩
    right
    have hu := choice S hS x.1.val l (by omega) hl
    dsimp only at hu
    rw [hi] at hu
    have hu' : g true y.1.val - g true x.1.val ≠ g false y.1.val - g false x.1.val ∧
        x.2.val + min (g true y.1.val - g true x.1.val)
          (g false y.1.val - g false x.1.val) < y.2.val := by
      have hm := mono e (show x.1.val ≤ y.1.val by omega)
      cases d <;> cases e <;> omega
    obtain ⟨r,hr,hr'⟩ := hu hu'.1 x.2.val (by omega)
    refine ⟨r,hr,?_⟩
    change ∀ u v, (u,x) ∈ P → (y,v) ∈ P → ∀ n, ok n u → ok (n+r) v
    intro u v hu hv n hn
    change u.1.val = x.1.val ∧ u.2.val ≤ x.2.val at hu
    change y.1.val = v.1.val ∧ y.2.val ≤ v.2.val at hv
    unfold ok at hn ⊢
    rw [hu.1] at hn
    rw [← hv.1]
    have := hr' n (by omega)
    omega
  have ht : s ∈ (A true).preimage^[k] {t} := by
    rw [w]
    simp [s,t,zero,high]
  apply weighted hp P A T ref trans left right la ra agree s t ht ok
  · exact Or.inl ⟨rfl,Nat.zero_le _⟩
  · simp [ok,t,low.not_ge,cost.not_ge]
  · intro n x y h he
    have hy := (w false 1 x y).1 ((unroll_one _ _ _ _).2 ⟨y,he,Set.mem_singleton _⟩)
    unfold ok at h ⊢
    have hi := move x.1.val n (by omega)
    rw [hy.1] at hi
    omega
  · intro n r x y hn hh
    exact hh x y (ref _) (ref _) n hn


/- For odd k, an inexpensive balanced list of changes of length
is necessary whenever each odd occurrence can use one of the proposed
alternatives. The height counts one mark every two steps. -/
lemma odd_cost {Ss : List (List ℕ)} {k : ℕ} (hk : k % 2 = 1)
    (B : ℕ → ℕ → Prop)
    (alt : ∀ S ∈ Ss, ∀ l ∈ S, l % 2 = 1 → ∃ r ∈ S, B l r) :
    let balance := fun L : List (ℕ × ℕ) =>
      L ≠ [] ∧ (∀ a ∈ L, B a.1 a.2) ∧
      (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
      (L.map (fun a => a.1 / 2 + 1)).sum ≤ (k+1)/2
    let heights := fun (g : Bool → ℕ → ℕ) (H : ℕ) (p : ℕ → ℕ → ℕ) =>
      (∀ d, g d 0 = 0) ∧ (∀ d, Monotone (g d)) ∧
      H ≤ g true k ∧ g false k < H ∧ H < p k k ∧
      (∀ i n, i < k → p (i+1) (n+1) ≤ p i n) ∧
      ∀ S ∈ Ss, ∀ i l, i+l ≤ k → l ∈ S →
      let a := g true (i+l) - g true i
      let b := g false (i+l) - g false i
      a ≠ b → ∀ h, h + min a b < H →
      ∃ r ∈ S, ∀ n, n = i ∨ p i n ≤ h → p (i+l) (n+r) ≤ h + min a b + 1
    (¬ ∃ L, balance L) → ∃ g H p, heights g H p := by
  intro balance heights no
  let H := (k+1)/2
  let g := fun (d : Bool) (i : ℕ) => if d then (i+1)/2 else i/2
  let costs := fun (i n : ℕ) => {z : ℕ | z = H+1 ∨
    ∃ L : List (ℕ × ℕ), L ≠ [] ∧ (∀ a ∈ L, B a.1 a.2) ∧
      i + (L.map Prod.snd).sum = n + (L.map Prod.fst).sum ∧
      z = (L.map (fun a => a.1 / 2 + 1)).sum}
  let p := fun (i n : ℕ) => sInf (costs i n)
  have mem (i n : ℕ) : p i n ∈ costs i n :=
    Nat.sInf_mem ⟨H+1,Or.inl rfl⟩
  have low : H < p k k := by
    by_contra! he
    rcases mem k k with h | ⟨L,hl,hb,hs,hc⟩
    · omega
    · exact no ⟨L,hl,hb,by omega,by rw [← hc]; exact he⟩
  refine ⟨g,H,p,fun d => by cases d <;> rfl,?_,le_rfl,?_,low,?_,?_⟩
  · intro d i j h
    cases d <;> simp only [g, if_true, Bool.false_eq_true, if_false] <;> omega
  · change k/2 < (k+1)/2
    omega
  · intro i n _
    apply Nat.sInf_le
    rcases mem i n with h | ⟨L,hl,hb,hs,hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨L,hl,hb,by omega,hc⟩
  · intro S hS i l hi hl
    simp only [g, if_true, Bool.false_eq_true, if_false]
    intro hdiff h hh
    have ho : l % 2 = 1 := by omega
    obtain ⟨r,hr,hbr⟩ := alt S hS l hl ho
    have hm : min ((i+l+1)/2 - (i+1)/2) ((i+l)/2-i/2) = l/2 := by omega
    rw [hm] at hh
    refine ⟨r,hr,?_⟩
    intro n hn
    rw [hm]
    rcases hn with rfl | hle
    · have hmem : l/2+1 ∈ costs (n+l) (n+r) := by
        right
        refine ⟨[(l,r)], by simp, by simpa using hbr, ?_, by simp⟩
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      exact (Nat.sInf_le hmem).trans (by omega)
    · rcases mem i n with hcap | ⟨L,_,hs,hw,hc⟩
      · omega
      have hmem : l/2+1+p i n ∈ costs (i+l) (n+r) := by
        right
        refine ⟨(l,r)::L, by simp, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hbr
          · exact hs a ha'
        · simp only [List.map_cons,List.sum_cons]
          omega
        · simp only [List.map_cons,List.sum_cons,hc]
      exact (Nat.sInf_le hmem).trans (by omega)


/- The earlier special case of a cut on one chain is covered by the
height test. It is useful, in particular, when there is no singleton. -/
lemma chain_heights {Ss : List (List ℕ)} {k : ℕ}
    (f : ℕ → Bool) (p : ℕ → ℕ → Prop)
    (hf : f 0 ≠ f k) (hp : p 0 0)
    (hs : ∀ i n, i < k → p i n → p (i+1) (n+1))
    (hw : ∀ S ∈ Ss, ∀ i l, i+l ≤ k → l ∈ S → f i ≠ f (i+l) →
      ∃ r ∈ S, ∀ n, p i n → p (i+l) (n+r) ∧ n+r ≠ i+l) :
    let heights := fun (g : Bool → ℕ → ℕ) (H : ℕ) (p : ℕ → ℕ → ℕ) =>
      (∀ d, g d 0 = 0) ∧ (∀ d, Monotone (g d)) ∧
      H ≤ g true k ∧ g false k < H ∧ H < p k k ∧
      (∀ i n, i < k → p (i+1) (n+1) ≤ p i n) ∧
      ∀ S ∈ Ss, ∀ i l, i+l ≤ k → l ∈ S →
      let a := g true (i+l) - g true i
      let b := g false (i+l) - g false i
      a ≠ b → ∀ h, h + min a b < H →
      ∃ r ∈ S, ∀ n, n = i ∨ p i n ≤ h → p (i+l) (n+r) ≤ h + min a b + 1
    ∃ g H q, heights g H q := by
  classical
  intro heights
  let c := fun i => if f i = f 0 then (0 : ℕ) else 1
  let g := fun (d : Bool) (i : ℕ) => if d then i+c i else i
  let q := fun i n => if p i n ∧ n ≠ i then (0 : ℕ) else k+2
  have one (i : ℕ) : c i ≤ 1 := by unfold c; split <;> omega
  have dia (i : ℕ) (hi : i ≤ k) : p i i := by
    induction i with
    | zero => exact hp
    | succ i ih => exact hs i i (by omega) (ih (by omega))
  refine ⟨g,k+1,q,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d
    simp [g,c]
  · intro d i j hij
    by_cases he : i = j
    · rw [he]
    · have := one i
      cases d <;> simp only [g, if_true, Bool.false_eq_true, if_false] <;> omega
  · simp [g,c,Ne.symm hf]
  · simp [g]
  · simp [q]
  · intro i n hi
    unfold q
    split
    · omega
    · rename_i hn
      split
      · rename_i ht
        exact (hn ⟨hs _ _ hi ht.1,by omega⟩).elim
      · omega
  · intro S hS i l hi hl
    simp only [g, if_true, Bool.false_eq_true, if_false]
    intro he h hh
    have hne : f i ≠ f (i+l) := by
      intro eq
      have hc : c i = c (i+l) := by simp [c,eq]
      omega
    obtain ⟨r,hr,hg⟩ := hw S hS i l hi hl hne
    refine ⟨r,hr,?_⟩
    intro n hn
    have hu : p i n := by
      rcases hn with rfl | hn
      · exact dia _ (by omega)
      · unfold q at hn
        split at hn
        · exact (by assumption : p i n ∧ n ≠ i).1
        · omega
    have hv := hg n hu
    simp [q,hv.1,hv.2]

lemma heights_negative {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) :
    let heights := fun (g : Bool → ℕ → ℕ) (H : ℕ) (p : ℕ → ℕ → ℕ) =>
      (∀ d, g d 0 = 0) ∧ (∀ d, Monotone (g d)) ∧
      H ≤ g true k ∧ g false k < H ∧ H < p k k ∧
      (∀ i n, i < k → p (i+1) (n+1) ≤ p i n) ∧
      ∀ S ∈ Ss, ∀ i l, i+l ≤ k → l ∈ S →
      let a := g true (i+l) - g true i
      let b := g false (i+l) - g false i
      a ≠ b → ∀ h, h + min a b < H →
      ∃ r ∈ S, ∀ n, n = i ∨ p i n ≤ h → p (i+l) (n+r) ≤ h + min a b + 1
    (∃ g H p, heights g H p) → ¬ Determines Ss k := by
  rintro heights ⟨g,H,p,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  exact height_obstruction hp g H p h₁ h₂ h₃ h₄ h₅ h₆ h₇

/- Exact criterion for the square view together with arbitrary even
views and two-element views pairing an odd length with an even one.
An odd occurrence may also be covered by a pair in a smaller view. -/
lemma paired_iff {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l)
    (hk : k % 2 = 1) (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2) :
    let B := fun s t : ℕ => s % 2 = 1 ∧ t % 2 = 0 ∧
      ∃ S ∈ Ss, s ∈ S ∧ t ∈ S ∧ ∀ l ∈ S, l = s ∨ l = t
    let balance := fun L : List (ℕ × ℕ) =>
      L ≠ [] ∧ (∀ a ∈ L, B a.1 a.2) ∧
      (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
      (L.map (fun a => a.1 / 2 + 1)).sum ≤ (k+1)/2
    (∀ S ∈ Ss, ∀ l ∈ S, l % 2 = 1 → ∃ r ∈ S, B l r) →
      (Determines Ss k ↔ ∃ L, balance L) := by
  intro B balance alt
  constructor
  · intro det
    by_contra hn
    exact heights_negative hp (odd_cost hk B alt hn) det
  · intro hb
    by_contra hn
    obtain ⟨m,E,s,t,hv,ht,hf⟩ := finite_failure hn
    let R : Bool → SetRel (Fin m) (Fin m) := fun d => {z | E d z.1 z.2}
    have w (d : Bool) (n : ℕ) (x y : Fin m) :
        x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [unroll_one, Walk]
        exact exists_congr fun z => and_congr_right fun _ => ih z
    have hv' (S : List ℕ) (hS : S ∈ Ss) (x y : Fin m) :
        (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
        (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}) := by
      simp only [w]
      exact hv S hS x y
    exact hf ((w _ _ _ _).1 (balanced_forces hk (R true) (R false) hv' h2 hb s t
      ((w _ _ _ _).2 ht)))


lemma paint (I : ℕ → Prop) (G : ℕ → ℕ → Prop)
    (span : (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i))
    (X Y : Bool → ℕ → Prop)
    (stepX : ∀ i j, I i → I j → G i j → ∀ d, X d i → X (!d) i ∨ X (!d) j)
    (stepY : ∀ i j, I i → I j → G i j → ∀ d, Y d i → Y (!d) i ∨ Y (!d) j)
    (cross : ∀ i, I i → ∀ d, X d i → Y (!d) i → False)
    (a : ℕ) (ha : I a) (left : X true a) (right : Y true a) :
    ∃ c : ℕ → Bool, c a = true ∧
      (∀ i, I i → ∀ d, (X d i ↔ c i = d) ∧ (Y d i ↔ c i = d)) ∧
      ∀ i j, I i → I j → G i j → c j = !c i := by
  classical
  have close (i j) (hi : I i) (hj : I j) (h : G i j) (d : Bool) (hx : X d i) (hy : Y d i) :
      X (!d) j ∧ Y (!d) j := by
    refine ⟨(stepX i j hi hj h d hx).resolve_left (fun hn => ?_),
      (stepY i j hi hj h d hy).resolve_left (cross i hi d hx)⟩
    exact cross i hi (!d) hn (by simpa using hy)
  have both := span (fun i => ∃ d, X d i ∧ Y d i) ⟨a,ha,true,left,right⟩
    (by
      rintro i j hi hj h ⟨d,hx,hy⟩
      exact ⟨!d,close i j hi hj h d hx hy⟩)
  let c := fun i => decide (X true i)
  have exact_col (i) (hi : I i) (d) : (X d i ↔ c i = d) ∧ (Y d i ↔ c i = d) := by
    obtain ⟨t,hx,hy⟩ := both i hi
    have nX : ¬ X (!t) i := fun h => cross i hi (!t) h (by simpa using hy)
    have nY : ¬ Y (!t) i := cross i hi t hx
    cases t <;> cases d <;> simp only [Bool.not_true,Bool.not_false] at nX nY <;>
      simp [c,hx,hy,nX,nY]
  refine ⟨c, (exact_col a ha _).1.mp left,exact_col,?_⟩
  intro i j hi hj h
  exact (exact_col _ hj _).1.mp (close i j hi hj h _ ((exact_col i hi _).1.mpr rfl)
    ((exact_col i hi _).2.mpr rfl)).1

lemma alternating {k : ℕ} (hk : 5 ≤ k)
    (G : ℕ → ℕ → Prop) :
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i) →
    ∀ c e : ℕ → Bool, c 1 = true →
      (∀ i j, I i → I j → G i j → c j = !c i) →
      (∀ i j, I i → I j → G i j → e j = !e i) →
      (∀ i, I (i+2) → e (i+2) = c i) →
      ∀ i, I i → (e i = true ↔ i % 4 = 3) := by
  intro I span c e hc flip flip' shift
  have h1 : I 1 := by unfold I; omega
  have h3 : I 3 := by unfold I; omega
  have main (q : ℕ → Bool) (hq : ∀ i j, I i → I j → G i j → q j = !q i)
      (h : e 1 = q 1) : ∀ i, I i → e i = q i := by
    refine span (fun i => e i = q i) ⟨1,h1,h⟩ ?_
    intro i j hi hj hG hx
    rw [flip' i j hi hj hG,hq i j hi hj hG,hx]
  have ne : e 1 ≠ c 1 := by
    intro heq
    have eq := main c flip heq
    have all (n : ℕ) (hn : I n) : e n = true := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases h : n = 1
        · rwa [h,heq]
        have ii : I (n-2) := by unfold I at *; omega
        have h' := ih (n-2) (by unfold I at hn; omega) ii
        rw [eq _ ii] at h'
        have hi : n-2+2 = n := by unfold I at hn; omega
        simpa only [hi] using (shift _ (by rwa [hi])).trans h'
    have edge : ∃ i j, I i ∧ I j ∧ G i j := by
      by_contra! h
      have eq' := span (· = 1) ⟨1,h1,rfl⟩ (fun i j hi hj he _ => (h i j hi hj he).elim) 3 h3
      omega
    obtain ⟨i,j,hi,hj,hG⟩ := edge
    have t := flip' i j hi hj hG
    simp only [all i hi,all j hj] at t
    contradiction
  have opp : ∀ i, I i → e i = !c i := by
    apply main (fun i => !c i)
    · intro i j hi hj hG
      rw [flip i j hi hj hG]
    · rw [hc] at ne ⊢
      cases h : e 1
      · rfl
      · exact (ne h).elim
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i = 1
    · simp [h,opp _ h1,hc]
    have ii : I (i-2) := by unfold I at *; omega
    have h' := ih (i-2) (by unfold I at hi; omega) ii
    have heq : i-2+2 = i := by unfold I at hi; omega
    have hs := shift (i-2) (by rwa [heq])
    rw [heq] at hs
    rw [hs]
    rw [opp _ ii] at h'
    cases h : c (i-2) <;> simp [h] at h' ⊢ <;> omega


lemma even_swap {X : Type} {Ss : List (List ℕ)}
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2) :
    ∀ d e n, n % 2 = 0 → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y} := by
  obtain ⟨S,hS,hs,hall⟩ := h2
  have step (d e : Bool) (x y : X) (h : x ∈ (R d).preimage^[2] {y}) :
      x ∈ (R e).preimage^[2] {y} := by
    have hh (a : Bool) : x ∈ (R a).preimage^[2] {y} ↔
        ∃ n ∈ S, x ∈ (R a).preimage^[n] {y} := by
      refine ⟨fun u => ⟨2,hs,u⟩,?_⟩
      rintro ⟨n,hn,h'⟩
      rwa [hall n hn] at h'
    rw [hh] at h ⊢
    cases d <;> cases e
    · exact h
    · exact (hv S hS x y).2 h
    · exact (hv S hS x y).1 h
    · exact h
  intro d e n hn x y
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2,by omega⟩
  clear hn
  induction m generalizing y with
  | zero => exact id
  | succ m ih =>
    rw [Nat.mul_succ,pre_plus,pre_plus]
    rintro ⟨z,hx,hy⟩
    exact ⟨z,ih _ hx,step d e z y hy⟩

lemma flip_view {X : Type} {Ss : List (List ℕ)}
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (he : ∀ d e n, n % 2 = 0 → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y}) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    ∀ i j, bond i j → ∀ d x y, x ∈ (R d).preimage^[i] {y} →
      x ∈ (R (!d)).preimage^[i] {y} ∨ x ∈ (R (!d)).preimage^[j] {y} := by
  rintro bond _ _ ⟨S,hS,a,ha,b,hb,hall,l,hl,rfl,rfl⟩ d x y h
  obtain ⟨z,hx,hy⟩ := (pre_plus _ _ _ _ _).1 h
  have ht := he d (!d) l hl z y hy
  have h' : ∃ n ∈ S, x ∈ (R (!d)).preimage^[n] {z} := by
    cases d
    · exact (hv S hS x z).2 ⟨a,ha,hx⟩
    · exact (hv S hS x z).1 ⟨a,ha,hx⟩
  obtain ⟨n,hn,hw⟩ := h'
  rcases hall n hn with rfl | rfl
  · exact Or.inl ((pre_plus _ _ _ _ _).2 ⟨z,hw,ht⟩)
  · exact Or.inr ((pre_plus _ _ _ _ _).2 ⟨z,hw,ht⟩)


/- In the first block any alternative is allowed. An independently
chosen list of forced changes in the even tail can correct its length. -/
lemma flexible_forces {X : Type} {Ss : List (List ℕ)} {k : ℕ}
    (hk : k % 2 = 1) (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2)
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    let correct := fun l r : ℕ => ∃ L : List (ℕ × ℕ),
      (∀ a ∈ L, a.1 % 2 = 1 ∧ a.2 % 2 = 0 ∧ bond a.1 a.2) ∧
      l + (L.map Prod.fst).sum = r + (L.map Prod.snd).sum ∧
      l/2 + 1 + (L.map (fun a => a.1/2+1)).sum ≤ (k+1)/2
    (∃ S ∈ Ss, ∃ l ∈ S, l % 2 = 1 ∧ ∀ r ∈ S, correct l r) →
    ∀ s t, s ∈ (R true).preimage^[k] {t} → s ∈ (R false).preimage^[k] {t} := by
  rintro bond correct ⟨S,hS,l,hl,ho,hfix⟩ s t ht
  have he := even_swap R hv h2
  have hb := flip_view R hv he
  obtain ⟨_,_,_,hcap⟩ := hfix l hl
  have eq : k = l + (k-l) := by omega
  obtain ⟨y,hx,hy⟩ := (pre_plus (R true) l (k-l) s t).1 (by rwa [← eq])
  obtain ⟨r,hr,hw⟩ := (hv S hS s y).1 ⟨l,hl,hx⟩
  obtain ⟨L,good,bal,small⟩ := hfix r hr
  by_contra bad
  obtain ⟨m,hm,hval⟩ := change_blocks (A := R true) (B := R false)
    (fun n hn u v => ⟨he true false n hn u v,he false true n hn u v⟩) L
    (fun p hp => ⟨(good p hp).1,(good p hp).2.1,hb _ _ (good p hp).2.2 false⟩)
    l (k-l) ho (by omega) s y t hx (he true false (k-l) (by omega) y t hy)
    (by rwa [← eq])
  apply bad
  rw [show k = r+m by omega]
  exact (pre_plus _ _ _ _ _).2 ⟨y,hw,hm⟩


/- A balanced list fitting in the budget contains at most one
entry whose odd length exceeds half the available width. -/
set_option maxHeartbeats 900000 in
lemma flexible_required {Ss : List (List ℕ)} {k : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k) (hk : k % 2 = 1) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    let forced := fun l r : ℕ => r % 2 = 0 ∧ bond l r
    let correct := fun l r : ℕ => ∃ L : List (ℕ × ℕ),
      (∀ a ∈ L, a.1 % 2 = 1 ∧ a.2 % 2 = 0 ∧ bond a.1 a.2) ∧
      l + (L.map Prod.fst).sum = r + (L.map Prod.snd).sum ∧
      l/2 + 1 + (L.map (fun a => a.1/2+1)).sum ≤ (k+1)/2
    (∀ S ∈ Ss, ∀ l ∈ S, l % 2 = 1 → 2*l+1 ≤ k → ∃ r ∈ S, forced l r) →
    Determines Ss k → ∃ S ∈ Ss, ∃ l ∈ S, l % 2 = 1 ∧ ∀ r ∈ S, correct l r := by
  intro bond forced correct cover det
  by_contra miss
  let B := fun l r : ℕ => l % 2 = 1 ∧ ¬ correct l r ∧ (2*l+1 ≤ k → forced l r)
  have choices (S) (hS : S ∈ Ss) (l) (hl : l ∈ S) (ho : l % 2 = 1) :
      ∃ r ∈ S, B l r := by
    by_cases low : 2*l+1 ≤ k
    · obtain ⟨r,hr,h⟩ := cover S hS l hl ho low
      refine ⟨r,hr,ho,?_,fun _ => h⟩
      rintro ⟨T,good,bal,cost⟩
      obtain ⟨_,U,hU,a,ha,b,hb,hall,d,hd,rfl,rfl⟩ := h
      refine miss ⟨U,hU,a,ha,by omega,?_⟩
      intro u hu
      rcases hall u hu with rfl | rfl
      · refine ⟨[],by simp, rfl,?_⟩
        simp only [List.map_nil,List.sum_nil]
        omega
      · exact ⟨T,good,by omega,by omega⟩
    · have pick : ∃ r ∈ S, ¬ correct l r := by
        by_contra! fail
        exact miss ⟨S,hS,l,hl,ho,fail⟩
      obtain ⟨r,hr,hr'⟩ := pick
      exact ⟨r,hr,ho,hr',fun h => (low h).elim⟩
  have pos : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n := fun S hS n hn => (bounds S hS n hn).1
  refine heights_negative pos ?_ det
  apply odd_cost hk B choices
  rintro ⟨L,nonempty,good,bal,cost⟩
  have hp : ∃ p ∈ L, (2*p.1+1 ≤ k → ∀ a ∈ L, 2*a.1+1 ≤ k) := by
    by_cases h : ∀ a ∈ L, 2*a.1+1 ≤ k
    · cases L with
      | nil => exact (nonempty rfl).elim
      | cons p L => exact ⟨p,by simp,fun _ => h⟩
    · push Not at h
      obtain ⟨p,hp,hp'⟩ := h
      exact ⟨p,hp,fun h => (by omega : False).elim⟩
  obtain ⟨p,hp,top⟩ := hp
  have perm := List.perm_cons_erase hp
  let fee := fun a : ℕ × ℕ => a.1/2+1
  change (L.map fee).sum ≤ _ at cost
  rw [(perm.map Prod.fst).sum_eq,(perm.map Prod.snd).sum_eq] at bal
  rw [(perm.map fee).sum_eq] at cost
  simp only [List.map_cons,List.sum_cons] at bal cost
  refine (good p hp).2.1 ⟨L.erase p,?_,bal,cost⟩
  intro a ha
  have ha' := List.mem_of_mem_erase ha
  refine ⟨(good a ha').1,(good a ha').2.2 ?_⟩
  by_cases h : 2*p.1+1 ≤ k
  · exact top h a ha'
  have lt : fee a ≤ ((L.erase p).map fee).sum := List.le_sum_of_mem (List.mem_map_of_mem ha)
  unfold fee at cost lt
  omega


/- Only the short odd occurrences need a pair, and that pair
may itself be obtained by translating a smaller view. -/
lemma flexible_iff {Ss : List (List ℕ)} {k : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k) (hk : k % 2 = 1) (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    let forced := fun l r : ℕ => r % 2 = 0 ∧ bond l r
    let correct := fun l r : ℕ => ∃ L : List (ℕ × ℕ),
      (∀ a ∈ L, a.1 % 2 = 1 ∧ a.2 % 2 = 0 ∧ bond a.1 a.2) ∧
      l + (L.map Prod.fst).sum = r + (L.map Prod.snd).sum ∧
      l/2 + 1 + (L.map (fun a => a.1/2+1)).sum ≤ (k+1)/2
    (∀ S ∈ Ss, ∀ l ∈ S, l % 2 = 1 → 2*l+1 ≤ k → ∃ r ∈ S, forced l r) →
    (Determines Ss k ↔ ∃ S ∈ Ss, ∃ l ∈ S, l % 2 = 1 ∧ ∀ r ∈ S, correct l r) := by
  intro bond forced correct cover
  refine ⟨flexible_required bounds hk cover,?_⟩
  intro hb
  by_contra hn
  obtain ⟨m,E,s,t,hv,ht,hf⟩ := finite_failure hn
  let R : Bool → SetRel (Fin m) (Fin m) := fun d => {z | E d z.1 z.2}
  have w (d : Bool) (n : ℕ) (x y : Fin m) :
      x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one, Walk]
      exact exists_congr fun z => and_congr_right fun _ => ih z
  have hv' (S : List ℕ) (hS : S ∈ Ss) (x y : Fin m) :
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}) := by
    simp only [w]
    exact hv S hS x y
  exact hf ((w _ _ _ _).1 (flexible_forces hk h2 R hv' hb s t
    ((w _ _ _ _).2 ht)))


/- Split a witnessing walk at a single edge. For the outside segments
at complementary odd lengths, the two opposite colours cannot occur
together. The swaps propagate this through the graph of lengths. -/
lemma paint_walk {X : Type} {k : ℕ} (hk : k % 2 = 1) (R : Bool → SetRel X X)
    (he : ∀ d e n, n % 2 = 0 → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y})
    (G : ℕ → ℕ → Prop) (s t : X) (bad : s ∉ (R false).preimage^[k] {t}) :
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i) →
    (∀ i j, I i → I j → G i j → G (k-1-i) (k-1-j)) →
    (∀ i j, I i → I j → G i j → ∀ d x y, x ∈ (R d).preimage^[i] {y} →
      x ∈ (R (!d)).preimage^[i] {y} ∨ x ∈ (R (!d)).preimage^[j] {y}) →
    ∀ a, I a → ∀ x y, s ∈ (R true).preimage^[a] {x} →
      x ∈ (R true).preimage^[1] {y} → y ∈ (R true).preimage^[k-1-a] {t} →
    ∃ c : ℕ → Bool, c a = true ∧
      (∀ i, I i → ∀ d, (s ∈ (R d).preimage^[i] {x} ↔ c i = d) ∧
        (y ∈ (R d).preimage^[k-1-i] {t} ↔ c i = d)) ∧
      ∀ i j, I i → I j → G i j → c j = !c i := by
  intro I span rev sw a ha x y hx hxy hy
  have mate (i : ℕ) (hi : I i) : I (k-1-i) := by unfold I at *; omega
  refine paint I G span (fun d i => s ∈ (R d).preimage^[i] {x})
    (fun d i => y ∈ (R d).preimage^[k-1-i] {t})
    (fun i j hi hj g d => sw i j hi hj g d _ _)
    (fun i j hi hj g d => sw _ _ (mate i hi) (mate j hj) (rev i j hi hj g) d _ _) ?_
    a ha hx hy
  intro i hi d h₁ h₂
  unfold I at hi
  apply bad
  cases d
  · rw [show k = i+(1+(k-1-i)) by omega]
    exact (pre_plus _ _ _ _ _).2 ⟨x,h₁,he true false _ (by omega) _ _
      ((pre_plus _ _ _ _ _).2 ⟨y,hxy,h₂⟩)⟩
  · rw [show k = i+1+(k-1-i) by omega]
    exact (pre_plus _ _ _ _ _).2 ⟨y,he true false _ (by omega) _ _
      ((pre_plus _ _ _ _ _).2 ⟨x,h₁,hxy⟩),h₂⟩

lemma two_cuts {X : Type} {k : ℕ} (hk : k % 2 = 1) (hk' : 5 ≤ k)
    (R : Bool → SetRel X X) (he : ∀ d e n, n % 2 = 0 → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y})
    (G : ℕ → ℕ → Prop) (s t : X) (good : s ∈ (R true).preimage^[k] {t})
    (bad : s ∉ (R false).preimage^[k] {t}) :
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i) →
    (∀ i j, I i → I j → G i j → G (k-1-i) (k-1-j)) →
    (∀ i j, I i → I j → G i j → ∀ d x y, x ∈ (R d).preimage^[i] {y} →
      x ∈ (R (!d)).preimage^[i] {y} ∨ x ∈ (R (!d)).preimage^[j] {y}) →
    ∃ x y, x ∈ (R true).preimage^[1] {y} ∧
      (∀ i, I i → (s ∈ (R true).preimage^[i] {x} ↔ i%4 = 3) ∧
        (s ∈ (R false).preimage^[i] {x} ↔ i%4 = 1)) ∧
      (∀ i, I i → (y ∈ (R true).preimage^[i] {t} ↔ i%4 = (k-4)%4) ∧
        (y ∈ (R false).preimage^[i] {t} ↔ i%4 ≠ (k-4)%4)) ∧
      ∀ i j, I i → I j → G i j → (j % 4 = 3 ↔ i % 4 ≠ 3) := by
  intro I span rev sw
  have split : s ∈ (R true).preimage^[1+(1+(1+(1+(k-1-3))))] {t} := by
    rwa [show 1+(1+(1+(1+(k-1-3))) )= k by omega]
  obtain ⟨a,sa,h⟩ := (pre_plus _ 1 _ _ _).1 split
  obtain ⟨b,ab,h⟩ := (pre_plus _ 1 _ _ _).1 h
  obtain ⟨x,bx,h⟩ := (pre_plus _ 1 _ _ _).1 h
  obtain ⟨y,xy,yt⟩ := (pre_plus _ 1 _ _ _).1 h
  have ax : a ∈ (R true).preimage^[2] {x} := (pre_plus _ 1 1 _ _).2 ⟨b,ab,bx⟩
  have sx : s ∈ (R true).preimage^[3] {x} := (pre_plus _ 1 2 _ _).2 ⟨a,sa,ax⟩
  have bt : b ∈ (R true).preimage^[k-1-1] {t} := by
    rw [show k-1-1 = 1+(1+(k-1-3)) by omega]
    exact (pre_plus _ _ _ _ _).2 ⟨x,bx,h⟩
  obtain ⟨c,hc,wc,fc⟩ := paint_walk hk R he G s t bad span rev sw 1 (by constructor <;> omega)
    a b sa ab bt
  obtain ⟨e,_,we,fe⟩ := paint_walk hk R he G s t bad span rev sw 3 (by constructor <;> omega)
    x y sx xy yt
  have shift (i) (hi : I (i+2)) : e (i+2) = c i := by
    have hi' : I i := by unfold I at *; omega
    exact (we _ hi _).1.mp ((pre_plus _ _ _ _ _).2
      ⟨a,(wc _ hi' _).1.mpr rfl,he true _ 2 rfl _ _ ax⟩)
  have alt := alternating hk' G span c e hc fc fe shift
  refine ⟨x,y,xy,?_,?_,?_⟩
  · intro i hi
    rw [(we i hi true).1,(we i hi false).1,Bool.eq_false_iff,Ne,alt i hi]
    unfold I at hi
    exact ⟨Iff.rfl,by omega⟩
  · intro i hi
    have hi' : I (k-1-i) := by unfold I at *; omega
    have ht := we _ hi' true
    have hf := we _ hi' false
    rw [show k-1-(k-1-i) = i by unfold I at hi; omega] at ht hf
    rw [ht.2,hf.2,Bool.eq_false_iff,Ne,alt _ hi']
    unfold I at hi
    constructor <;> omega
  · intro i j hi hj hg
    rw [Ne,← alt _ hj, ← alt _ hi, fe i j hi hj hg]
    simp


set_option maxHeartbeats 1200000 in
lemma three_sections {X : Type} {k : ℕ} (hk : k % 2 = 1) (hk' : 5 ≤ k)
    (R : Bool → SetRel X X) (he : ∀ d e n, n % 2 = 0 → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y})
    (G : ℕ → ℕ → Prop) (s t : X) (good : s ∈ (R true).preimage^[k] {t})
    (bad : s ∉ (R false).preimage^[k] {t}) :
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    let seg := fun (x y : X) (a : ℕ) => ∀ i, I i →
      (x ∈ (R true).preimage^[i] {y} ↔ i%4 = a%4) ∧
      (x ∈ (R false).preimage^[i] {y} ↔ i%4 ≠ a%4)
    (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i) →
    (∀ i j, I i → I j → G i j → G (k-1-i) (k-1-j)) →
    (∀ i j, I i → I j → G i j → ∀ d x y, x ∈ (R d).preimage^[i] {y} →
      x ∈ (R (!d)).preimage^[i] {y} ∨ x ∈ (R (!d)).preimage^[j] {y}) →
    ∃ x y, seg s x 3 ∧ seg x y 1 ∧ seg y t (k-4) := by
  intro I seg span rev sw
  obtain ⟨x,y,hxy,hx,hz,_⟩ := two_cuts hk hk' R he G s t good bad span rev sw
  have h1 : I 1 := by unfold I; omega
  have one := (hx 1 h1).2.mpr rfl
  have rules (i : ℕ) (hi : I i) :
      (x ∈ (R true).preimage^[i] {y} → i%4 = 1) ∧
      (x ∈ (R false).preimage^[i] {y} → i%4 = 3) := by
    unfold I at hi
    have hr : I (k-1-i) := by unfold I; omega
    have join (h : x ∈ (R false).preimage^[i+(k-1-i)] {t}) : False := by
      apply bad
      rw [show k = 1+(i+(k-1-i)) by omega]
      exact (pre_plus _ _ _ _ _).2 ⟨x,one,h⟩
    constructor
    · intro h
      by_contra hn
      apply join
      exact he true false _ (by omega) _ _ ((pre_plus _ _ _ _ _).2
        ⟨y,h,(hz _ hr).1.mpr (by omega)⟩)
    · intro h
      by_contra hn
      exact join ((pre_plus _ _ _ _ _).2 ⟨y,h,(hz _ hr).2.mpr (by omega)⟩)
  have exists_col : ∀ i, I i → ∃ d, x ∈ (R d).preimage^[i] {y} := by
    refine span (fun i => ∃ d, x ∈ (R d).preimage^[i] {y}) ⟨1,h1,true,hxy⟩ ?_
    rintro i j hi hj h ⟨d,hd⟩
    refine ⟨!d,(sw i j hi hj h d _ _ hd).resolve_left ?_⟩
    intro hn
    obtain ⟨on,off⟩ := rules i hi
    cases d
    · have := off hd
      have := on hn
      omega
    · have := on hd
      have := off hn
      omega
  refine ⟨x,y,?_,?_,hz⟩
  · intro i hi
    obtain ⟨ht,hf⟩ := hx i hi
    refine ⟨ht,hf.trans ?_⟩
    unfold I at hi
    omega
  · intro i hi
    obtain ⟨a,b⟩ := rules i hi
    obtain ⟨d,h⟩ := exists_col i hi
    unfold I at hi
    cases d
    · have := b h
      exact ⟨⟨a,by intro; omega⟩,iff_of_true h (by omega)⟩
    · have := a h
      exact ⟨iff_of_true h (by omega),⟨fun hw => by have := b hw; omega,by intro; omega⟩⟩

lemma need_even {X : Type} {k : ℕ} (hk : k % 2 = 1)
    (R : Bool → SetRel X X) (even : ∀ d e n, n % 2 = 0 → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y}) (S : List ℕ) (l : ℕ)
    (hv : ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (bound : ∀ n ∈ S, n < k) (hl : l ∈ S) (ho : l % 2 = 1)
    (mod4 : ∀ n ∈ S, n % 2 = 1 → n % 4 = l % 4)
    (small : ∀ n ∈ S, n % 2 = 0 → 2*n ≤ k) :
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    let seg := fun (x y : X) (a : ℕ) => ∀ i, I i →
      (x ∈ (R true).preimage^[i] {y} ↔ i%4 = a%4) ∧
      (x ∈ (R false).preimage^[i] {y} ↔ i%4 ≠ a%4)
    ∀ x y a, seg x y a →
      ∃ n ∈ S, n % 2 = 0 ∧ 2*n ≤ k ∧ x ∈ (R false).preimage^[n] {y} := by
  intro I seg x y a h
  have oi (n : ℕ) (hn : n ∈ S) (ho' : n%2 = 1) : I n := by
    have := bound n hn
    unfold I
    omega
  by_cases he : l%4 = a%4
  · obtain ⟨n,hn,h'⟩ := (hv x y).1 ⟨l,hl,(h _ (oi l hl ho)).1.mpr he⟩
    have hn' : n % 2 = 0 := by
      by_contra he'
      have o : n%2 = 1 := by omega
      exact (h _ (oi n hn o)).2.mp h' ((mod4 n hn o).trans he)
    exact ⟨n,hn,hn',small _ hn hn',h'⟩
  · obtain ⟨n,hn,h'⟩ := (hv x y).2 ⟨l,hl,(h _ (oi l hl ho)).2.mpr he⟩
    have hn' : n % 2 = 0 := by
      by_contra he'
      have o : n%2 = 1 := by omega
      exact he ((mod4 n hn o).symm.trans ((h _ (oi n hn o)).1.mp h'))
    exact ⟨n,hn,hn',small _ hn hn',even true false n hn' x y h'⟩


/- Three small even alternatives would leave three odd complementary
lengths. Their residues modulo four cannot simultaneously be those
of the three positive segments. -/
set_option maxHeartbeats 1300000 in
lemma connected_forces {X : Type} {Ss : List (List ℕ)} {k : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l ∧ l < k) (hk : k % 2 = 1) (hk' : 5 ≤ k)
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2)
    (wall : ∃ S ∈ Ss, ∃ l ∈ S, l % 2 = 1 ∧ (∀ n ∈ S, n % 2 = 1 → n % 4 = l % 4) ∧
      ∀ n ∈ S, n % 2 = 0 → 2*n ≤ k)
    (span : let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    let G := fun i j => bond i j ∧ bond (k-1-i) (k-1-j)
    (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i)) :
    ∀ s t, s ∈ (R true).preimage^[k] {t} → s ∈ (R false).preimage^[k] {t} := by
  intro s t good
  by_contra bad
  let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
  let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
  let G := fun i j => bond i j ∧ bond (k-1-i) (k-1-j)
  have he := even_swap R hv h2
  have rev : ∀ i j, I i → I j → G i j → G (k-1-i) (k-1-j) := by
    intro i j hi hj h
    unfold I at hi hj
    refine ⟨h.2,?_⟩
    rw [show k-1-(k-1-i)=i by omega,show k-1-(k-1-j)=j by omega]
    exact h.1
  obtain ⟨x,y,hx,hy,hz⟩ := three_sections hk hk' R he G s t good bad span rev
    (fun i j _ _ h => flip_view R hv he i j h.1)
  obtain ⟨S,hS,l,hl,ho,hom,small⟩ := wall
  have inc := need_even hk R he S l (hv S hS)
    (fun n hn => (bounds _ hS n hn).2) hl ho hom small
  obtain ⟨a,ha,ea,sa,wa⟩ := inc s x 3 hx
  obtain ⟨b,hb,eb,sb,wb⟩ := inc x y 1 hy
  obtain ⟨c,hc,ec,sc,wc⟩ := inc y t (k-4) hz
  have pa := (bounds _ hS _ ha).1
  have pb := (bounds _ hS _ hb).1
  have pc := (bounds _ hS _ hc).1
  have ac : (k-b-c)%4 = 3 := by
    by_contra h
    have w := (hx (k-b-c) (by constructor <;> omega)).2.mpr h
    apply bad
    rw [show k = (k-b-c)+(b+c) by omega]
    exact (pre_plus _ _ _ _ _).2 ⟨x,w,(pre_plus _ _ _ _ _).2 ⟨y,wb,wc⟩⟩
  have bc : (k-a-c)%4 = 1 := by
    by_contra h
    have w := (hy (k-a-c) (by constructor <;> omega)).2.mpr h
    apply bad
    rw [show k = a+((k-a-c)+c) by omega]
    exact (pre_plus _ _ _ _ _).2 ⟨x,wa,(pre_plus _ _ _ _ _).2 ⟨y,w,wc⟩⟩
  have cc : (k-a-b)%4 = (k-4)%4 := by
    by_contra h
    have w := (hz (k-a-b) (by constructor <;> omega)).2.mpr h
    apply bad
    rw [show k = a+(b+(k-a-b)) by omega]
    exact (pre_plus _ _ _ _ _).2 ⟨x,wa,(pre_plus _ _ _ _ _).2 ⟨y,wb,w⟩⟩
  omega


/- On four phases the two colours rotate in opposite directions.
Expensive even-length moves reversing parity can be made public:
no walk of length k can use two, and exactly one changes parity. -/
set_option maxHeartbeats 1800000 in
lemma phase_four {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : k % 2 = 1)
    (alt : ∀ S ∈ Ss, ∀ l ∈ S, l % 2 = 1 →
      ∃ r ∈ S, (r % 2 = 1 ∧ r % 4 ≠ l % 4) ∨ (r % 2 = 0 ∧ k < 2*r)) :
    ¬ Determines Ss k := by
  let P : SetRel (Fin 4) (Fin 4) := {z | z.1.val % 2 = z.2.val % 2}
  let T : ℕ → SetRel (Fin 4) (Fin 4) := fun r =>
    {z | r % 2 = 0 ∧ k < 2*r ∧ z.1.val % 2 ≠ z.2.val % 2}
  let A : Bool → SetRel (Fin 4) (Fin 4) := fun d =>
    {z | z.2.val = (z.1.val + (if d then 1 else 3)) % 4}
  let p := fun (n : ℕ) (x : Fin 4) =>
    k < n ∨ x.val = 3*n % 4 ∨ (k < 2*n ∧ x.val % 2 ≠ n % 2)
  have w (d : Bool) (n : ℕ) (x y : Fin 4) :
      x ∈ (A d).preimage^[n] {y} ↔
        y.val = (x.val + (if d then n else 3*n)) % 4 := by
    induction n generalizing x with
    | zero =>
      change x = y ↔ _
      rw [Fin.ext_iff]
      simp only [Nat.mul_zero, ite_self, Nat.add_zero]
      omega
    | succ n ih =>
      rw [unroll_one]
      constructor
      · rintro ⟨z,hz,h⟩
        change z.val = (x.val+(if d then 1 else 3)) % 4 at hz
        rw [ih] at h
        cases d <;> simp only [if_true,Bool.false_eq_true,if_false] at * <;> omega
      · intro h
        refine ⟨⟨(x.val+(if d then 1 else 3))%4,by omega⟩,rfl,(ih _).2 ?_⟩
        cases d <;> simp only [if_true,Bool.false_eq_true,if_false] at * <;> omega
  let t : Fin 4 := ⟨k%4,by omega⟩
  refine weighted_alt hp P A T (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ (0 : Fin 4) t
    ((w _ _ _ _).2 (by simp [t])) p (Or.inr (Or.inl rfl)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨z,h₁,h₂⟩ := SetRel.mem_comp.mp h
    exact Eq.trans (show x.val % 2 = z.val % 2 from h₁) h₂
  · rintro r ⟨x,y⟩ h
    obtain ⟨z,h₁,h₂⟩ := SetRel.mem_comp.mp h
    exact ⟨h₂.1,h₂.2.1,fun e => h₂.2.2 (Eq.trans (Eq.symm h₁) e)⟩
  · rintro r ⟨x,y⟩ h
    obtain ⟨z,h₁,h₂⟩ := SetRel.mem_comp.mp h
    exact ⟨h₁.1,h₁.2.1,fun e => h₁.2.2 (Eq.trans e (Eq.symm h₂))⟩
  · rintro d e ⟨x,y⟩ h
    obtain ⟨z,h₁,h₂⟩ := SetRel.mem_comp.mp h
    change x.val % 2 = z.val % 2 at h₁
    change y.val = (z.val+(if d then 1 else 3))%4 at h₂
    apply SetRel.mem_comp.mpr
    refine ⟨⟨(x.val+(if e then 1 else 3))%4,by omega⟩,rfl,?_⟩
    change ((x.val+(if e then 1 else 3))%4)%2 = y.val%2
    split_ifs at * <;> omega
  · rintro d e ⟨x,y⟩ h
    obtain ⟨z,h₁,h₂⟩ := SetRel.mem_comp.mp h
    change z.val = (x.val+(if d then 1 else 3))%4 at h₁
    change z.val % 2 = y.val % 2 at h₂
    apply SetRel.mem_comp.mpr
    refine ⟨⟨(y.val+(if e then 3 else 1))%4,by omega⟩,?_,?_⟩
    · change x.val%2 = ((y.val+(if e then 3 else 1))%4)%2
      split_ifs at * <;> omega
    · change y.val = ((y.val+(if e then 3 else 1))%4+(if e then 1 else 3))%4
      split_ifs <;> omega
  · intro d e S hS l hl x y h
    rw [w] at h
    by_cases hd : d = e
    · subst e
      exact ⟨l,hl,Or.inl ((w _ _ _ _).2 h)⟩
    by_cases ho : l % 2 = 1
    · obtain ⟨r,hr,hr'⟩ := alt S hS l hl ho
      refine ⟨r,hr,?_⟩
      rcases hr' with ⟨hr₁,hr₂⟩ | ⟨hr₁,hr₂⟩
      · left
        rw [w]
        cases d <;> cases e <;> first | exact (hd rfl).elim | (simp only [if_true, if_false, Bool.false_eq_true] at h ⊢; omega)
      · refine Or.inr ⟨hr₁,hr₂,?_⟩
        change x.val % 2 ≠ y.val % 2
        split_ifs at * <;> omega
    · refine ⟨l,hl,Or.inl ((w _ _ _ _).2 ?_)⟩
      split_ifs at * <;> omega
  · simp only [p,t]
    omega
  · intro n x y h he
    change y.val = (x.val+3)%4 at he
    unfold p at h ⊢
    omega
  · intro n r x y h he
    change r % 2 = 0 ∧ k < 2*r ∧ x.val % 2 ≠ y.val % 2 at he
    unfold p at h ⊢
    omega


lemma phase_barrier {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l)
    (hk : k % 2 = 1) (hd : Determines Ss k) :
    ∃ S ∈ Ss, ∃ l ∈ S, l % 2 = 1 ∧ (∀ n ∈ S, n % 2 = 1 → n % 4 = l % 4) ∧
      ∀ n ∈ S, n % 2 = 0 → 2*n ≤ k := by
  by_contra h
  refine phase_four hp hk ?_ hd
  intro S hS l hl ho
  by_contra hn
  apply h
  refine ⟨S,hS,l,hl,ho,?_,?_⟩
  · intro n hmem odd
    exact Classical.byContradiction fun ne => hn ⟨n,hmem,Or.inl ⟨odd,ne⟩⟩
  · intro n hmem even
    exact le_of_not_gt fun gt => hn ⟨n,hmem,Or.inr ⟨even,gt⟩⟩

/- In particular the connected case covers all strict families
containing {2} and {1,3}, with arbitrary further views. -/
lemma connected_iff {Ss : List (List ℕ)} {k : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l ∧ l < k) (hk : k % 2 = 1) (hk' : 5 ≤ k)
    (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2)
    (span : let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    let G := fun i j => bond i j ∧ bond (k-1-i) (k-1-j)
    (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i)) :
    Determines Ss k ↔ ∃ S ∈ Ss, ∃ l ∈ S, l % 2 = 1 ∧ (∀ n ∈ S, n % 2 = 1 → n % 4 = l % 4) ∧
      ∀ n ∈ S, n % 2 = 0 → 2*n ≤ k := by
  refine ⟨phase_barrier (fun S hS l hl => (bounds _ hS _ hl).1) hk,?_⟩
  intro wall
  by_contra hn
  obtain ⟨m,E,s,t,hv,ht,hf⟩ := finite_failure hn
  let R : Bool → SetRel (Fin m) (Fin m) := fun d => {z | E d z.1 z.2}
  have w (d : Bool) (n : ℕ) (x y : Fin m) :
      x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one, Walk]
      exact exists_congr fun z => and_congr_right fun _ => ih z
  have hv' (S : List ℕ) (hS : S ∈ Ss) (x y : Fin m) :
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}) := by
    simp only [w]
    exact hv S hS x y
  exact hf ((w _ _ _ _).1 (connected_forces bounds hk hk' R hv' h2 wall span s t
    ((w _ _ _ _).2 ht)))


lemma one_three_span {Ss : List (List ℕ)} {k : ℕ} (hk : k % 2 = 1)
    (h : ∃ S ∈ Ss, 1 ∈ S ∧ 3 ∈ S ∧ ∀ l ∈ S, l = 1 ∨ l = 3) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    let I := fun i : ℕ => i % 2 = 1 ∧ i+2 ≤ k
    let G := fun i j => bond i j ∧ bond (k-1-i) (k-1-j)
    (∀ P : ℕ → Prop, (∃ i, I i ∧ P i) →
      (∀ i j, I i → I j → G i j → P i → P j) → ∀ i, I i → P i) := by
  intro bond I G P start close
  obtain ⟨S,hS,h1,h3,hall⟩ := h
  have step (i j : ℕ) (hi : I i) (hj : I j) (eq : i+2 = j ∨ j+2 = i) : bond i j := by
    unfold I at hi hj
    rcases eq with eq | eq
    · exact ⟨S,hS,1,h1,3,h3,hall,i-1,by omega,by omega,by omega⟩
    · exact ⟨S,hS,3,h3,1,h1,fun n h => (hall n h).symm,j-1,by omega,by omega,by omega⟩
  have move (i j : ℕ) (hi : I i) (hj : I j) (eq : i+2 = j ∨ j+2 = i) : P i → P j := by
    refine close i j hi hj ⟨step _ _ hi hj eq,step _ _ ?_ ?_ ?_⟩ <;>
      unfold I at * <;> omega
  obtain ⟨a,ha,hp⟩ := start
  have base : P 1 := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases he : a = 1
      · rwa [← he]
      have hd : I (a-2) := by unfold I at *; omega
      exact ih (a-2) (by unfold I at ha; omega) hd
        (move a _ ha hd (by unfold I at ha; omega) hp)
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases he : i = 1
    · rwa [he]
    have hd : I (i-2) := by unfold I at *; omega
    exact move _ _ hd hi (by unfold I at hi; omega) (ih _ (by unfold I at hi; omega) hd)


/- A chain with two mutually accessible middle states. Transitions in
a finite additive group carry a fixed increment, in coordinates
depending on the state and on the choice of relation. -/
lemma corridor_walk {G : Type} [AddCommGroup G] (p : ℕ) (a : G) (v : ℕ → G) :
    let Y := Fin (2*p+2) × G
    let step := fun i j : ℕ => i+1 = j ∨ (p ≤ i ∧ i ≤ p+1 ∧ p ≤ j ∧ j ≤ p+1)
    let R : SetRel Y Y := {e | step e.1.1.val e.2.1.val ∧
      e.1.2 + v e.1.1.val + a = e.2.2 + v e.2.1.val}
    ∀ n, 1 ≤ n → ∀ x y : Y, x ∈ R.preimage^[n] {y} ↔
      (x.1.val+n = y.1.val ∨
        x.1.val ≤ p+1 ∧ p ≤ y.1.val ∧ y.1.val ≤ x.1.val+n) ∧
      x.2 + v x.1.val + n • a = y.2 + v y.1.val := by
  intro Y step R n hn x y
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n generalizing x with
    | zero =>
      simp only [unroll_one, Function.iterate_zero_apply, Set.mem_singleton_iff,
        exists_eq_right]
      change (step x.1.val y.1.val ∧ _) ↔ _
      exact and_congr (by unfold step; omega) (by simp)
    | succ n ih =>
      rw [unroll_one]
      constructor
      · rintro ⟨z,⟨hs,he⟩,hw⟩
        obtain ⟨hm,hv⟩ := (ih z).mp hw
        change step x.1.val z.1.val at hs
        change x.2 + v x.1.val + a = z.2 + v z.1.val at he
        refine ⟨by unfold step at hs; omega,?_⟩
        rw [← hv, ← he, succ_nsmul]
        abel
      · rintro ⟨hs,he⟩
        have mid : ∃ u : Fin (2*p+2), step x.1.val u.val ∧
            (u.val+(n+1) = y.1.val ∨
              u.val ≤ p+1 ∧ p ≤ y.1.val ∧ y.1.val ≤ u.val+(n+1)) := by
          by_cases h : x.1.val = p+1 ∧ y.1.val ≤ x.1.val+(n+1)
          · exact ⟨x.1,by unfold step; omega,by omega⟩
          · refine ⟨⟨x.1.val+1,by omega⟩,Or.inl rfl,?_⟩
            dsimp only
            omega
        obtain ⟨u,hu,hm⟩ := mid
        let z : Y := (u,x.2 + v x.1.val + a - v u.val)
        have hz : z.2 + v z.1.val = x.2 + v x.1.val + a := sub_add_cancel _ _
        refine ⟨z,⟨hu,hz.symm⟩,(ih z).mpr ⟨hm,?_⟩⟩
        rw [hz, ← he]
        rw [add_smul (n+1) 1 a, one_smul]
        abel


lemma corridor_safety {p k : ℕ} (hp : 1 ≤ p) (hk : 2*p+1 ≤ k) :
  let P := fun i n : ℕ => (i < p → n = i) ∧ (p ≤ i → p ≤ n) ∧ (i = p+1 → p < n)
  let B := fun i n : ℕ => P i n ∧
    (p+1 < i → n+(2*p+1-i) ≠ k) ∧ (i ≤ p+1 → k < n+p ∨ (i = p ∧ n+p = k))
  (∀ i j n : ℕ, j ≤ 2*p+1 → (i+1 = j ∨ (p ≤ i ∧ i ≤ p+1 ∧ p ≤ j ∧ j ≤ p+1)) →
    (P i n → P j (n+1)) ∧ (B i n → B j (n+1))) ∧
  ∀ i j : ℕ, i ≤ p+1 → p ≤ j → j ≤ 2*p+1 →
    (i = 0 → j ≠ p+1) → (i = p → j ≠ 2*p+1) →
    let jump := fun l : ℕ => ∀ n, P i n → n+l ≤ k → B j (n+l)
    (i < p ∧ p+1 < j ∧ ∀ l, p ≤ l → i+l+(2*p+1-j) ≠ k → jump l) ∨
    ((∀ l, p ≤ l → j ≤ i+l) ∧ (∀ l, k ≤ l+p → jump l)) := by
  intro P B
  constructor
  · intro i j n hj h
    simp only [B,P]
    omega
  intro i j hi hj hj' h0 h1 jump
  by_cases h : i < p ∧ p+1 < j
  · refine Or.inl ⟨h.1,h.2,?_⟩
    intro l hl he n hn hnk
    simp only [B,P] at hn ⊢
    omega
  · refine Or.inr ⟨by intros; omega,?_⟩
    intro l hl n hn hnk
    simp only [B,P] at hn ⊢
    omega


set_option maxHeartbeats 1200000 in
lemma corridor_negative {Ss : List (List ℕ)} {k p : ℕ}
    (hp : 1 ≤ p) (hk : 2*p+1 ≤ k)
    (lo : ∀ S ∈ Ss, ∀ n ∈ S, p ≤ n)
    {G : Type} [AddCommGroup G] [Finite G] (a : G) (g : ℕ → G)
    (diff : g 0 ≠ g k)
    (cut : ∀ S ∈ Ss, ∀ n ∈ S, (∀ r ∈ S, r = n) → ∀ i, i+n ≤ k → g i = g (i+n))
    (alt : ∀ S ∈ Ss, (∃ m ∈ S, k ≤ m+p) ∨
      ∀ n ∈ S, ∀ i j, ∃ l ∈ S, l • a + g i = n • a + g j) :
    ¬ Determines Ss k := by
  let Y := Fin (2*p+2) × G
  let step := fun i j : ℕ => i+1 = j ∨ (p ≤ i ∧ i ≤ p+1 ∧ p ≤ j ∧ j ≤ p+1)
  let coord := fun i : ℕ =>
    if i < p then i else if i = p then k else if i = p+1 then 0 else k-(2*p+1-i)
  let v := fun (d : Bool) (i : ℕ) => if d then (0 : G) else g (coord i)
  let R : Bool → SetRel Y Y := fun d => {e | step e.1.1.val e.2.1.val ∧
      e.1.2 + v d e.1.1.val + a = e.2.2 + v d e.2.1.val}
  let P := fun i n : ℕ => (i < p → n = i) ∧ (p ≤ i → p ≤ n) ∧ (i = p+1 → p < n)
  let B := fun i n : ℕ => P i n ∧
    (p+1 < i → n+(2*p+1-i) ≠ k) ∧ (i ≤ p+1 → k < n+p ∨ (i = p ∧ n+p = k))
  let s : Y := (⟨0,by omega⟩,0)
  let t : Y := (⟨2*p+1,by omega⟩,k • a)
  have left : coord 0 = 0 := by simp [coord,show 0 < p by omega]
  have right : coord (2*p+1) = k := by unfold coord; split_ifs <;> omega
  have path (d : Bool) (n) (hn : 1 ≤ n) (x y : Y) : x ∈ (R d).preimage^[n] {y} ↔
      (x.1.val+n = y.1.val ∨
        x.1.val ≤ p+1 ∧ p ≤ y.1.val ∧ y.1.val ≤ x.1.val+n) ∧
      x.2 + v d x.1.val + n • a = y.2 + v d y.1.val :=
    corridor_walk p a (v d) n hn x y
  obtain ⟨fwd,gs⟩ := corridor_safety hp hk
  refine add_jumps (Ss := Ss) (k := k) (fun S hS n hn => le_trans hp (lo S hS n hn))
    (by omega) R s t (fun x => {n | P x.1.val n}) (fun x => {n | B x.1.val n})
    (fun _ _ hn => hn.1) (by simp [P,s])
    (by simp only [B,P,t, Set.mem_ofPred_eq]; omega) ?_ ?_ ?_ ?_
  · intro d x y he n _
    exact fwd x.1.val y.1.val n (by omega) he.1
  · apply (path true k (by omega) s t).mpr
    refine ⟨?_,by simp [s,t,v]⟩
    simp only [s,t]
    omega
  · intro h
    have he := ((path false k (by omega) s t).mp h).2
    simp only [s,t,v, Bool.false_eq_true,if_false,left,right,zero_add] at he
    rw [add_comm] at he
    exact diff (add_left_cancel he)
  rintro S hS d x y ⟨n,hn,h⟩
  have hpn := lo S hS n hn
  obtain ⟨hw,he⟩ := (path d n (by omega) x y).mp h
  by_cases same : g (coord x.1.val) = g (coord y.1.val)
  · refine Or.inl ⟨n,hn,(path _ n (by omega) x y).mpr ⟨hw,?_⟩⟩
    cases d <;> simp only [v, same, if_true, Bool.false_eq_true,if_false, Bool.not_true,
      Bool.not_false, add_zero] at he ⊢
    · rw [add_right_comm] at he
      exact add_right_cancel he
    · rw [add_right_comm,he]
  have hx : x.1.val ≤ p+1 := by omega
  have hy : p ≤ y.1.val := by omega
  have s0 : x.1.val = 0 → y.1.val ≠ p+1 := by
    intro h₁ h₂
    apply same
    simp [h₁,h₂,left,coord]
  have s1 : x.1.val = p → y.1.val ≠ 2*p+1 := by
    intro h₁ h₂
    apply same
    rw [h₁,h₂,right]
    simp [coord]
  rcases gs x.1.val y.1.val hx hy (by omega) s0 s1 with ⟨hl,hr,fill⟩ | ⟨enough,fill⟩
  · obtain ⟨l,hl',hne⟩ : ∃ l ∈ S, x.1.val+l+(2*p+1-y.1.val) ≠ k := by
      by_contra! hnone
      have dn := hnone n hn
      have eq := cut S hS n hn (fun r h => by have := hnone r h; omega) x.1.val (by omega)
      apply same
      rw [show coord x.1.val = x.1.val by simp [coord,hl],
        show coord y.1.val = x.1.val+n by unfold coord; split_ifs <;> omega]
      exact eq
    exact Or.inr ⟨l,hl',fill l (lo S hS _ hl') hne⟩
  rcases alt S hS with ⟨l,hl,hm⟩ | hshort
  · exact Or.inr ⟨l,hl,fill _ hm⟩
  left
  cases d
  · obtain ⟨l,hl,eq⟩ := hshort n hn (coord y.1.val) (coord x.1.val)
    refine ⟨l,hl,(path _ l (le_trans hp (lo S hS _ hl)) _ _).mpr
      ⟨Or.inr ⟨hx,hy,enough l (lo S hS _ hl)⟩,?_⟩⟩
    simp only [v,Bool.false_eq_true,if_false,Bool.not_false,if_true,add_zero] at he ⊢
    apply add_right_cancel (b := g (coord y.1.val))
    rw [add_assoc,eq,← add_assoc,add_right_comm,he]
  · obtain ⟨l,hl,eq⟩ := hshort n hn (coord x.1.val) (coord y.1.val)
    refine ⟨l,hl,(path _ l (le_trans hp (lo S hS _ hl)) _ _).mpr
      ⟨Or.inr ⟨hx,hy,enough l (lo S hS _ hl)⟩,?_⟩⟩
    simp only [v,Bool.false_eq_true,if_false,Bool.not_true,if_true,add_zero] at he ⊢
    rw [add_right_comm,add_assoc,eq,← add_assoc,he]


lemma corridor_barrier {Ss : List (List ℕ)} {k p : ℕ}
    (hp : 1 ≤ p) (hk : 2*p+1 ≤ k)
    (lo : ∀ S ∈ Ss, ∀ n ∈ S, p ≤ n)
    (cut : ∃ f : ℕ → Bool, f 0 ≠ f k ∧
      ∀ S ∈ Ss, ∀ n ∈ S, (∀ r ∈ S, r = n) → ∀ i, i+n ≤ k → f i = f (i+n))
    (det : Determines Ss k) :
    ∀ b : ℕ, 1 ≤ b → ∃ S ∈ Ss, (∀ n ∈ S, n+p < k) ∧
      ∃ n ∈ S, ∀ l ∈ S, l % (2*b) ≠ (n+b) % (2*b) := by
  obtain ⟨f,hf,cf⟩ := cut
  intro b hb
  have : NeZero (2*b) := ⟨by omega⟩
  let G := ZMod (2*b)
  let g := fun i => if f i then (b : G) else 0
  have nb : (b : G) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at he
    omega
  have bb : (b : G) + b = 0 := by
    rw [← Nat.cast_add, show b+b = 2*b by omega, ZMod.natCast_self]
  by_contra bad
  apply corridor_negative hp hk lo (1 : G) g ?_ ?_ ?_ det
  · intro h
    cases e : f 0 <;> cases e' : f k <;> simp [g,e,e',nb,Ne.symm nb] at h hf
  · intro S hS n hn ha i hi
    simp only [g,cf _ hS _ hn ha i hi]
  intro S hS
  by_cases big : ∃ m ∈ S, k ≤ m+p
  · exact Or.inl big
  right
  intro n hn i j
  by_cases e : f i = f j
  · exact ⟨n,hn,by simp only [g,e]⟩
  have hshort : ∀ m ∈ S, m+p < k := fun m hm => lt_of_not_ge (fun h => big ⟨m,hm,h⟩)
  obtain ⟨l,hl,he⟩ : ∃ l ∈ S, l % (2*b) = (n+b) % (2*b) := by
    by_contra! h
    exact bad ⟨S,hS,hshort,n,hn,h⟩
  have eq : (l : G) = (n : G) + b := by
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  refine ⟨l,hl,?_⟩
  simp only [nsmul_eq_mul,mul_one,eq,add_assoc]
  cases ei : f i <;> cases ej : f j <;> simp [ei,ej,g,bb] at e ⊢

lemma monochrome_short {Ss : List (List ℕ)} {k p : ℕ}
    (hp : 1 ≤ p) (hk : 2*p+1 ≤ k) (lo : ∀ S ∈ Ss, ∀ n ∈ S, p ≤ n)
    (cut : ∃ f : ℕ → Bool, f 0 ≠ f k ∧
      ∀ S ∈ Ss, ∀ n ∈ S, (∀ r ∈ S, r = n) → ∀ i, i+n ≤ k → f i = f (i+n))
    (det : Determines Ss k) :
    ∃ S ∈ Ss, ∃ n ∈ S, ∀ l ∈ S, l+p < k ∧ l%2 = n%2 := by
  obtain ⟨S,hS,short,n,hn,same⟩ := corridor_barrier hp hk lo cut det 1 le_rfl
  exact ⟨S,hS,n,hn,fun l hl => ⟨short _ hl, by have := same l hl; omega⟩⟩


/- A pair of adjacent views can be moved through an arbitrary word.
This works with an arbitrary step d between the two lengths. -/
lemma spread_pair {X : Type} (R T : SetRel X X) (p d : ℕ) :
    let A := R.preimage
    let B := T.preimage
    (∀ a, A^[p] a ∪ A^[p+d] a = B^[p] a ∪ B^[p+d] a) →
    (∀ a, A^[p+1] a ∪ A^[p+1+d] a = B^[p+1] a ∪ B^[p+1+d] a) →
    ∀ i j : ℕ, ∀ a : Set X,
      (p ≤ i → A^[i] (B^[j] a) ∪ A^[i+d] (B^[j] a) = A^[i+j] a ∪ A^[i+j+d] a) ∧
      (p ≤ j → A^[i] (B^[j] a) ∪ A^[i] (B^[j+d] a) = A^[i+j] a ∪ A^[i+j+d] a) := by
  intro A B h₁ h₂
  let V := fun a => A^[p] a ∪ A^[p+d] a
  have e (a) : V a = B^[p] a ∪ B^[p+d] a := h₁ _
  have advance (a) : V (B a) = A (V a) := by
    rw [e]
    change _ = R.preimage (_ ∪ _)
    rw [SetRel.preimage_union]
    change _ = A (A^[p] a) ∪ A (A^[p+d] a)
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply' A p a, ← Function.iterate_succ_apply' A (p+d) a,
      show (p+d).succ = p+1+d by omega, Nat.succ_eq_add_one, h₂]
  have swap (a) : B (V a) = A (V a) := by
    rw [← advance, e (B a), e a]
    change T.preimage (_ ∪ _) = _
    rw [SetRel.preimage_union]
    change B (B^[p] a) ∪ B (B^[p+d] a) = _
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply' B p a, ← Function.iterate_succ_apply' B (p+d) a]
  have shift (i : ℕ) (a) : V (B^[i] a) = A^[i] (V a) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', advance, ih, Function.iterate_succ_apply']
  have shift' (i : ℕ) (a) : B^[i] (V a) = A^[i] (V a) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, ← shift, swap, shift, Function.iterate_succ_apply']
  have dist (U : SetRel X X) (n : ℕ) (a b : Set X) :
      U.preimage^[n] (a ∪ b) = U.preimage^[n] a ∪ U.preimage^[n] b := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, SetRel.preimage_union]
  have out (n : ℕ) (a) : A^[n] (V a) = A^[n+p] a ∪ A^[n+p+d] a := by
    rw [Nat.add_assoc, Function.iterate_add_apply, Function.iterate_add_apply]
    exact dist R n _ _
  intro i j a
  constructor
  · intro hi
    obtain ⟨n,rfl⟩ : ∃ n, i = n+p := ⟨i-p,by omega⟩
    rw [← out, shift, ← Function.iterate_add_apply, out, show n+p+j = n+j+p by omega]
  · intro hj
    obtain ⟨n,rfl⟩ : ∃ n, j = n+p := ⟨j-p,by omega⟩
    have inner : B^[n+p] a ∪ B^[n+p+d] a = A^[n] (V a) := by
      rw [← shift', e, Nat.add_assoc, Function.iterate_add_apply, Function.iterate_add_apply]
      exact (dist T n _ _).symm
    have outer : A^[i] (B^[n+p] a ∪ B^[n+p+d] a) = _ := dist R i _ _
    rw [← outer, inner, ← Function.iterate_add_apply, out, Nat.add_assoc i n p]


lemma cover_pair {X : Type} (R T : SetRel X X) (p d : ℕ) :
    let A := R.preimage
    let B := T.preimage
    (∀ a, A^[p] a ∪ A^[p+d] a = B^[p] a ∪ B^[p+d] a) →
    (∀ a, A^[p+1] a ∪ A^[p+1+d] a = B^[p+1] a ∪ B^[p+1+d] a) →
    ∀ n i j, i+d = j → j ≤ n → ∀ x y : X, x ∈ B^[n] {y} →
    let Z := fun a b : ℕ => x ∈ A^[n-a] (B^[b] {y})
    (p ≤ i → (Z i i ∨ Z i j) ∧ (Z j i ∨ Z j j)) ∧
    (j+p ≤ n → (Z j i ∨ Z i i) ∧ (Z j j ∨ Z i j)) := by
  intro A B h₁ h₂ n i j e hj x y hx Z
  have f := spread_pair R T p d h₁ h₂
  have use (m : ℕ) (hm : p ≤ m) (h : n = m ∨ n = m+d) :
      x ∈ R.preimage^[m] {y} ∪ R.preimage^[m+d] {y} := by
    have g := (f 0 m {y}).2 hm
    simp only [Function.iterate_zero_apply, Nat.zero_add] at g
    rw [← g]
    rcases h with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  constructor
  · intro hp
    have row (a : ℕ) (ha : a = i ∨ a = j) : Z a i ∨ Z a j := by
      have h := (f (n-a) i {y}).2 hp
      rw [e] at h
      have u := use (n-a+i) (by omega) (by omega)
      change x ∈ A^[n-a+i] {y} ∪ A^[n-a+i+d] {y} at u
      rw [← h] at u
      exact u
    exact ⟨row i (Or.inl rfl),row j (Or.inr rfl)⟩
  · intro hp
    have col (b : ℕ) (hb : b = i ∨ b = j) : Z j b ∨ Z i b := by
      have h := (f (n-j) b {y}).1 (by omega)
      rw [show n-j+d = n-i by omega] at h
      have u := use (n-j+b) (by omega) (by omega)
      rw [← h] at u
      exact u
    exact ⟨col i (Or.inl rfl),col j (Or.inr rfl)⟩


/- Read the two sides of a cut in opposite orders. A length shift can
be propagated in either direction if either end has enough space. -/
set_option maxHeartbeats 800000 in
lemma span_forces {X : Type} (E F : SetRel X X) {c r : ℕ} (hcr : r ≤ c) :
    let A := E.preimage
    let B := F.preimage
    let pair := fun p d : ℕ => ∀ a : Set X, A^[p] a ∪ A^[p+d] a = B^[p] a ∪ B^[p+d] a
    A^[c] = B^[c] →
    (∀ P : ℕ → Prop, P r →
      (∀ i j p d : ℕ, i+d = j → j ≤ r → (p ≤ i ∨ j+p ≤ r) →
        pair p d → pair (p+1) d → (P i ↔ P j)) → P 0) →
    ∀ s t : X, s ∈ A^[r+c] {t} → s ∈ B^[r+c] {t} := by
  intro A B pair hc span s t h
  obtain ⟨z,hx,hy⟩ := (pre_plus E r c s t).mp h
  change s ∈ A^[r] {z} at hx
  change z ∈ A^[c] {t} at hy
  rw [hc] at hy
  let L := fun a b : ℕ => s ∈ B^[r-a] (A^[b] {z})
  let M := fun a b : ℕ => z ∈ A^[c-a] (B^[b] {t})
  by_contra bad
  have dis (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) : L a b → M b a → False := by
    intro hl hm
    obtain ⟨x,h₁,h₂⟩ := (pre_iter F (r-a) (A^[b] {z}) s).mp hl
    obtain ⟨y,h₃,h₄⟩ := (pre_iter E (c-b) (B^[a] {t}) z).mp hm
    have mid : x ∈ A^[c] {y} := by
      rw [← Nat.add_sub_of_le (le_trans hb hcr)]
      exact (pre_plus E _ _ _ _).mpr ⟨z,h₁,h₄⟩
    rw [hc] at mid
    apply bad
    rw [show r+c = r-a+(c+a) by omega]
    exact (pre_plus F _ _ _ _).mpr ⟨x,h₂,(pre_plus F _ _ _ _).mpr ⟨y,mid,h₃⟩⟩
  have h0 : L 0 0 := by
    apply span (fun i => L i i)
    · simpa [L] using hx
    intro i j p d e hj space h₁ h₂
    have l := cover_pair F E p d (fun u => (h₁ u).symm) (fun u => (h₂ u).symm) r i j e hj s z
      hx
    have m := cover_pair E F p d h₁ h₂ c i j e (by omega) z t
      hy
    have ii := dis i i (by omega) (by omega)
    have ij := dis i j (by omega) hj
    have jj := dis j j hj hj
    have ji := dis j i hj (by omega)
    rcases space with h | h
    · obtain ⟨li,lj⟩ := l.1 h
      obtain ⟨mi,mj⟩ := m.1 h
      exact ⟨fun a => lj.resolve_left (fun b => ji b (mi.resolve_left (ii a))),
        fun a => li.resolve_right (fun b => ij b (mj.resolve_right (jj a)))⟩
    · obtain ⟨li,lj⟩ := l.2 h
      obtain ⟨mi,mj⟩ := m.2 (by omega)
      exact ⟨fun a => lj.resolve_right (fun b => ij b (mi.resolve_right (ii a))),
        fun a => li.resolve_left (fun b => ji b (mj.resolve_left (jj a)))⟩
  exact dis 0 0 (by omega) (by omega) h0 (by simpa [M,hc] using hy)


lemma set_power_eq {X : Type} (E F : SetRel X X) (c : ℕ)
    (h : ∀ x y, x ∈ E.preimage^[c] {y} ↔ x ∈ F.preimage^[c] {y}) :
    E.preimage^[c] = F.preimage^[c] := by
  funext a
  ext x
  rw [pre_iter,pre_iter]
  exact exists_congr fun y => and_congr_right fun _ => h _ _

lemma pair_on_set {X : Type} (E F : SetRel X X) {Ss : List (List ℕ)}
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ E.preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ F.preimage^[n] {y}))
    {p q : ℕ} (pair : ∃ S ∈ Ss, p ∈ S ∧ q ∈ S ∧ ∀ n ∈ S, n = p ∨ n = q) :
    ∀ a, E.preimage^[p] a ∪ E.preimage^[q] a = F.preimage^[p] a ∪ F.preimage^[q] a := by
  obtain ⟨S,hS,hp,hq,all⟩ := pair
  have eq (A : SetRel X X) (a) (x) :
      x ∈ A.preimage^[p] a ∪ A.preimage^[q] a ↔
        ∃ y ∈ a, ∃ n ∈ S, x ∈ A.preimage^[n] {y} := by
    rw [Set.mem_union,pre_iter,pre_iter]
    constructor
    · rintro (⟨y,hy,h⟩|⟨y,hy,h⟩)
      · exact ⟨y,hy,p,hp,h⟩
      · exact ⟨y,hy,q,hq,h⟩
    · rintro ⟨y,hy,n,hn,h⟩
      rcases all n hn with rfl | rfl
      · exact Or.inl ⟨y,hy,h⟩
      · exact Or.inr ⟨y,hy,h⟩
  intro a
  ext x
  rw [eq,eq]
  exact exists_congr fun y => and_congr_right fun _ => hv S hS x y

lemma adjacent_extend {X : Type} {Ss : List (List ℕ)}
    (E F : SetRel X X) (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ E.preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ F.preimage^[n] {y}))
    (adj : ∀ p, 1 ≤ p → p ≤ 2 → ∃ S ∈ Ss, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n = p ∨ n = p+1)
    {c : ℕ} (hc : 2 ≤ c) (sing : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c) :
    ∀ k, c+2 ≤ k → E.preimage^[k] = F.preimage^[k] := by
  have base : E.preimage^[c] = F.preimage^[c] := by
    obtain ⟨S,hS,hs,all⟩ := sing
    have h := pair_on_set E F hv (p := c) (q := c)
      ⟨S,hS,hs,hs,fun n hn => Or.inl (all n hn)⟩
    funext a
    simpa only [Set.union_self] using h a
  have step (A B : SetRel X X) (h : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ A.preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ B.preimage^[n] {y}))
      (t r : ℕ) (hr : 2 ≤ r) (ht : r ≤ t) (eq : A.preimage^[t] = B.preimage^[t]) :
      ∀ s u, s ∈ A.preimage^[r+t] {u} → s ∈ B.preimage^[r+t] {u} := by
    refine span_forces A B ht eq ?_
    intro P top across
    have all (i) (hi : i ≤ r) : P (r-i) := by
      induction i with
      | zero => exact top
      | succ j ih =>
        exact (across (r-(j+1)) (r-j) 1 1 (by omega) (by omega) (by omega)
          (pair_on_set _ _ h (adj 1 le_rfl (by omega)))
          (pair_on_set _ _ h (adj 2 (by omega) le_rfl))).mpr (ih (by omega))
    simpa using all r le_rfl
  have grow (t r : ℕ) (hr : 2 ≤ r) (ht : r ≤ t) (eq : E.preimage^[t] = F.preimage^[t]) :
      E.preimage^[r+t] = F.preimage^[r+t] :=
    set_power_eq _ _ _ fun x y => ⟨step _ _ hv _ _ hr ht eq x y,
      step _ _ (fun S hS x y => (hv S hS x y).symm) _ _ hr ht eq.symm x y⟩
  have five (A B : SetRel X X) (h : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ A.preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ B.preimage^[n] {y})) (e : c = 2) :
      ∀ s u, s ∈ A.preimage^[5] {u} → s ∈ B.preimage^[5] {u} := by
    subst c
    refine balanced_forces (k := 5) (by decide) A B h sing
      ⟨[(1,2),(3,2)],by decide,?_,by decide,by decide⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨by decide,by decide,adj 1 le_rfl (by decide)⟩
    obtain ⟨S,hS,u,v,w⟩ := adj 2 (by decide) le_rfl
    exact ⟨by decide,by decide,S,hS,v,u,fun n hn => (w n hn).symm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h : c+4 ≤ k
    · have hh := grow (k-2) 2 le_rfl (by omega) (ih _ (by omega) (by omega))
      rwa [show 2+(k-2) = k by omega] at hh
    by_cases e : 2 = c ∧ k = 5
    · rw [e.2]
      exact set_power_eq _ _ _ fun x y =>
        ⟨five _ _ hv e.1.symm x y,five _ _ (fun S hS x y => (hv S hS x y).symm) e.1.symm x y⟩
    have hh := grow c (k-c) (by omega) (by omega) base
    rwa [show k-c+c = k by omega] at hh


lemma adjacent_last {X : Type} {Ss : List (List ℕ)} {c : ℕ} (hc : 2 ≤ c)
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (adj : ∀ p, 1 ≤ p → p ≤ 2 → ∃ S ∈ Ss, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n = p ∨ n = p+1)
    (sing : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (wall : ∃ S ∈ Ss, ∃ n ∈ S, ∀ l ∈ S, 1 ≤ l ∧ l < c ∧ l%2 = n%2) :
    ∀ s t, s ∈ (R true).preimage^[1+c] {t} → s ∈ (R false).preimage^[1+c] {t} := by
  have base : (R true).preimage^[c] = (R false).preimage^[c] := by
    obtain ⟨S,hS,hs,all⟩ := sing
    have h := pair_on_set _ _ hv (p := c) (q := c)
      ⟨S,hS,hs,hs,fun n hn => Or.inl (all n hn)⟩
    funext a
    simpa only [Set.union_self] using h a
  have around (n) (hn : 1 ≤ n) (d : Bool) (x y : X) :
      (x ∈ (R d).preimage^[n] {y} ∨ x ∈ (R d).preimage^[n+1] {y}) →
      (x ∈ (R (!d)).preimage^[n] {y} ∨ x ∈ (R (!d)).preimage^[n+1] {y}) := by
    have q := (spread_pair (R true) (R false) 1 1
      (pair_on_set _ _ hv (adj 1 le_rfl (by omega)))
      (pair_on_set _ _ hv (adj 2 (by omega) le_rfl)) 0 n {y}).2 hn
    simp only [Function.iterate_zero_apply,Nat.zero_add] at q
    have e := Set.ext_iff.mp q x
    rw [Set.mem_union,Set.mem_union] at e
    cases d
    · exact e.mp
    · exact e.mpr
  intro s t h
  obtain ⟨z,hx,hy⟩ := (pre_plus (R true) 1 c s t).mp h
  rw [base, show c = c-1+1 by omega, pre_plus] at hy
  obtain ⟨u,hu,ht⟩ := hy
  by_contra bad
  let L := fun (d : Bool) (i : ℕ) => s ∈ (R d).preimage^[i] {z}
  let M := fun (d : Bool) (i : ℕ) => z ∈ (R d).preimage^[c-i] {u}
  have cross (d i) (hi : i ≤ c) (hl : L d i) (hm : M d i) : False := by
    have atc : s ∈ (R d).preimage^[c] {u} := by
      rw [← Nat.add_sub_of_le hi]
      exact (pre_plus _ _ _ _ _).mpr ⟨z,hl,hm⟩
    have atf : s ∈ (R false).preimage^[c] {u} := by
      cases d
      · exact atc
      · rwa [base] at atc
    apply bad
    rw [Nat.add_comm]
    exact (pre_plus _ _ _ _ _).mpr ⟨u,atf,ht⟩
  let phase (n : ℕ) := decide (n%2 = 1)
  have move (i : ℕ) (hi : 1 ≤ i) (hi' : i+1 < c) (d : Bool) (hl : L d i) (hm : M (!d) i) :
      L (!d) (i+1) ∧ M d (i+1) := by
    have l := around i hi d s z (Or.inl hl)
    have m := around (c-(i+1)) (by omega) (!d) z u
      (Or.inr (by rw [show c-(i+1)+1 = c-i by omega]; exact hm))
    rw [Bool.not_not, show c-(i+1)+1 = c-i by omega] at m
    exact ⟨l.resolve_left (fun a => cross _ i (by omega) a hm),
      m.resolve_right (cross _ i (by omega) hl)⟩
  have all (n) (hn : 1 ≤ n) (hn' : n < c) : L (phase n) n ∧ M (!(phase n)) n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · subst n
        exact ⟨hx,hu⟩
      obtain ⟨l,m⟩ := ih (by omega) (by omega)
      have flip : phase (n+1) = !(phase n) := by
        by_cases hp : n % 2 = 1
        · simp [phase,hp,show (n+1)%2 ≠ 1 by omega]
        · simp [phase,hp,show (n+1)%2 = 1 by omega]
      rw [flip, Bool.not_not]
      exact move n (by omega) hn' _ l m
  obtain ⟨S,hS,n,hn,par⟩ := wall
  obtain ⟨h1,h2,_⟩ := par n hn
  have e (d : Bool) (l : ℕ) (hl : l ∈ S) (p : L d l) : ∃ m ∈ S, L (!d) m := by
    cases d
    · exact (hv _ hS _ _).mpr ⟨l,hl,p⟩
    · exact (hv _ hS _ _).mp ⟨l,hl,p⟩
  obtain ⟨m,hm,a⟩ := e _ n hn (all n h1 h2).1
  obtain ⟨hm1,hm2,eq⟩ := par m hm
  rw [show phase n = phase m by simp [phase,eq]] at a
  exact cross _ m hm2.le a (all m hm1 hm2).2


lemma needs_singleton {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n) (hk : 1 ≤ k) (hd : Determines Ss k) :
    ∃ S ∈ Ss, ∃ n ∈ S, n ≤ k ∧ ∀ r ∈ S, r = n := by
  apply no_detour_force hk
  rintro ⟨f,p,hf,h0,hs,hw⟩
  exact heights_negative hp (chain_heights f p hf h0 hs hw) hd

lemma adjacent_forces {X : Type} {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 3 ≤ k)
    (adj : ∀ p, 1 ≤ p → p ≤ 2 → ∃ S ∈ Ss, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n = p ∨ n = p+1)
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (sing : ∃ S ∈ Ss, ∃ c ∈ S, c ≤ k ∧ ∀ r ∈ S, r = c)
    (bar : (∃ S ∈ Ss, k ∈ S ∧ ∀ r ∈ S, r = k) ∨
      (∃ S ∈ Ss, ∃ n ∈ S, ∀ l ∈ S, l+1 < k ∧ l%2 = n%2)) :
    ∀ s t, s ∈ (R true).preimage^[k] {t} → s ∈ (R false).preimage^[k] {t} := by
  intro s t yes
  have exact_k (S) (hS : S ∈ Ss) (h : k ∈ S) (all : ∀ r ∈ S, r = k) :
      s ∈ (R false).preimage^[k] {t} := by
    obtain ⟨n,hn,hw⟩ := (hv S hS _ _).mp ⟨k,h,yes⟩
    rwa [all n hn] at hw
  rcases bar with ⟨S,hS,h,all⟩ | ⟨U,hU,n,hn,par⟩
  · exact exact_k S hS h all
  obtain ⟨S,hS,c,hs,le,all⟩ := sing
  have pos := hp S hS c hs
  by_cases eq : c = k
  · subst c
    exact exact_k S hS hs all
  by_cases one : c = 1
  · subst c
    have h := pair_on_set _ _ hv (p := 1) (q := 1)
      ⟨S,hS,hs,hs,fun r hr => Or.inl (all r hr)⟩
    have e : (R true).preimage = (R false).preimage := by
      funext a
      simpa only [Set.union_self,Function.iterate_one] using h a
    rwa [e] at yes
  by_cases h : c+2 ≤ k
  · rwa [adjacent_extend _ _ hv adj (c := c) (by omega) ⟨S,hS,hs,all⟩ k h] at yes
  have e : k = 1+c := by omega
  rw [e] at yes ⊢
  exact adjacent_last (c := c) (by omega) R hv adj ⟨S,hS,hs,all⟩
    ⟨U,hU,n,hn,fun l hl => ⟨hp U hU _ hl,by have := par l hl; omega,(par l hl).2⟩⟩ s t yes

/- With both {1,2} and {2,3}, a singleton below k-1 suffices. When
the only available singleton through k is k-1, the additional test
is a nonempty view below k-1 whose members all have the same parity. -/
lemma adjacent_iff {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : 3 ≤ k)
    (adj : ∀ p, 1 ≤ p → p ≤ 2 → ∃ S ∈ Ss, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n = p ∨ n = p+1) :
    Determines Ss k ↔
      (∃ S ∈ Ss, ∃ c ∈ S, c ≤ k ∧ ∀ r ∈ S, r = c) ∧
      ((∃ S ∈ Ss, k ∈ S ∧ ∀ r ∈ S, r = k) ∨
        (∃ S ∈ Ss, ∃ n ∈ S, ∀ l ∈ S, l+1 < k ∧ l%2 = n%2)) := by
  constructor
  · intro hd
    refine ⟨needs_singleton hp (by omega) hd,?_⟩
    by_contra h
    have cut : ∃ f : ℕ → Bool, f 0 ≠ f k ∧
        ∀ S ∈ Ss, ∀ n ∈ S, (∀ r ∈ S, r = n) → ∀ i, i+n ≤ k → f i = f (i+n) := by
      refine ⟨fun i => decide (i = 1 ∨ i = k),by simp [show 0 ≠ k by omega],?_⟩
      intro S hS n hn all i hi
      have h1 : n ≠ k := by
        intro en
        subst n
        exact h (Or.inl ⟨S,hS,hn,all⟩)
      have h2 : ¬ n+1 < k := fun he =>
        h (Or.inr ⟨S,hS,n,hn,fun l hl => by rw [all l hl]; exact ⟨he,rfl⟩⟩)
      by_cases e : i = 0
      · simp [e,show 0 ≠ k by omega,show n ≠ 1 by omega,h1]
      · simp [show i = 1 by omega,show 1+n = k by omega]
    exact h (Or.inr (monochrome_short (p := 1) le_rfl (by omega) hp cut hd))
  · rintro ⟨sing,bar⟩
    by_contra hn
    obtain ⟨m,E,s,t,hv,ht,hf⟩ := finite_failure hn
    let R : Bool → SetRel (Fin m) (Fin m) := fun d => {z | E d z.1 z.2}
    have w (d : Bool) (n : ℕ) (x y : Fin m) :
        x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [unroll_one, Walk]
        exact exists_congr fun z => and_congr_right fun _ => ih z
    apply hf
    apply (w _ _ _ _).mp
    refine adjacent_forces hp hk adj R ?_ sing bar s t ((w _ _ _ _).mpr ht)
    intro S hS x y
    simp only [w]
    exact hv S hS x y


/- Necessary clauses at length five. The four tables are the rows of the
first four powers in binary. Each implication lists all the available
responses needed in the other colour when the length itself fails. -/

set_option maxHeartbeats 4000000 in
lemma five_left {Ss : List (List ℕ)}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n < 5) (hd : Determines Ss 5) :
    ∃ S ∈ Ss, (1 ∈ S ∧ 2 ∉ S) ∨ (2 ∈ S ∧ 1 ∉ S ∧ 4 ∉ S) ∨ (4 ∈ S ∧ 2 ∉ S) := by
  let A : Bool → Fin 6 → ℕ := fun d =>
    if d then ![18,36,41,18,32,0] else ![36,41,18,36,32,0]
  let B : Bool → Fin 6 → ℕ := fun d =>
    if d then ![36,41,18,36,0,0] else ![18,36,41,18,0,0]
  let C : Bool → Fin 6 → ℕ := fun d =>
    if d then ![41,18,36,41,0,0] else ![41,18,36,41,0,0]
  let D : Bool → Fin 6 → ℕ := fun d =>
    if d then ![18,36,41,18,0,0] else ![36,41,18,36,0,0]
  let bit := fun (U : Fin 6 → ℕ) (x y : Fin 6) => Nat.testBit (U x) y.val = true
  have chk : ∀ d : Bool, ∀ i j : Fin 6,
      (bit (B d) i j ↔ ∃ z, bit (A d) i z ∧ bit (A d) z j) ∧
      (bit (C d) i j ↔ ∃ z, bit (A d) i z ∧ bit (B d) z j) ∧
      (bit (D d) i j ↔ ∃ z, bit (A d) i z ∧ bit (C d) z j) ∧
      (bit (A d) i j → bit (A (!d)) i j ∨ bit (B (!d)) i j) ∧
      (bit (B d) i j → bit (B (!d)) i j ∨ bit (A (!d)) i j ∧ bit (D (!d)) i j) ∧
      (bit (C d) i j → bit (C (!d)) i j) ∧
      (bit (D d) i j → bit (D (!d)) i j ∨ bit (B (!d)) i j) := by
    decide +kernel
  have sep : (∃ u, bit (A true) 0 u ∧ bit (D true) u 5) ∧
      ¬ (∃ u, bit (A false) 0 u ∧ bit (D false) u 5) := by
    decide +kernel
  let G := fun d => bit (A d)
  have e1 (d i j) : Walk (G d) 1 i j ↔ bit (A d) i j := by simp [Walk,G]
  have e2 (d i j) : Walk (G d) 2 i j ↔ bit (B d) i j := by
    rw [Walk, (chk d i j).1]
    simp only [e1,G]
  have e3 (d i j) : Walk (G d) 3 i j ↔ bit (C d) i j := by
    rw [Walk, (chk d i j).2.1]
    simp only [e2,G]
  have e4 (d i j) : Walk (G d) 4 i j ↔ bit (D d) i j := by
    rw [Walk, (chk d i j).2.2.1]
    simp only [e3,G]
  have e5 (d) : Walk (G d) 5 0 5 ↔ ∃ u, bit (A d) 0 u ∧ bit (D d) u 5 := by
    rw [Walk]
    simp only [e4,G]
  by_contra bad
  apply sep.2
  apply (e5 false).1
  refine (hd 6 (G true) (G false) ?_ 0 5).1 ((e5 true).2 sep.1)
  intro S hs i j
  have h := fun h => bad ⟨S,hs,h⟩
  have step (r : Bool) : query (G r) S i j → query (G (!r)) S i j := by
    rintro ⟨n,hn,p⟩
    have := bounds S hs n hn
    obtain ⟨_,_,_,a',b',c',d'⟩ := chk r i j
    rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega with rfl | rfl | rfl | rfl
    · rcases a' ((e1 r i j).1 p) with ok | u2
      · exact ⟨1,hn,(e1 _ _ _).2 ok⟩
      by_cases h2 : 2 ∈ S
      · exact ⟨2,h2,(e2 _ _ _).2 u2⟩
      exact (h (Or.inl ⟨hn,h2⟩)).elim
    · rcases b' ((e2 r i j).1 p) with ok | ⟨u1,u4⟩
      · exact ⟨2,hn,(e2 _ _ _).2 ok⟩
      by_cases h1 : 1 ∈ S
      · exact ⟨1,h1,(e1 _ _ _).2 u1⟩
      by_cases h4 : 4 ∈ S
      · exact ⟨4,h4,(e4 _ _ _).2 u4⟩
      exact (h (Or.inr (Or.inl ⟨hn,h1,h4⟩))).elim
    · exact ⟨3,hn,(e3 _ _ _).2 (c' ((e3 r i j).1 p))⟩
    · rcases d' ((e4 r i j).1 p) with ok | u2
      · exact ⟨4,hn,(e4 _ _ _).2 ok⟩
      by_cases h2 : 2 ∈ S
      · exact ⟨2,h2,(e2 _ _ _).2 u2⟩
      exact (h (Or.inr (Or.inr ⟨hn,h2⟩))).elim
  exact ⟨step true,step false⟩

set_option maxHeartbeats 4000000 in
lemma five_right {Ss : List (List ℕ)}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n < 5) (hd : Determines Ss 5) :
    ∃ S ∈ Ss, (1 ∈ S ∧ 2 ∉ S ∧ 4 ∉ S) ∨ (2 ∈ S ∧ 1 ∉ S ∧ 4 ∉ S) ∨ (4 ∈ S ∧ 3 ∉ S) := by
  let A : Bool → Fin 10 → ℕ := fun d =>
    if d then ![578,20,264,144,416,0,32,902,10,64] else ![580,264,18,164,136,0,32,902,20,64]
  let B : Bool → Fin 10 → ℕ := fun d =>
    if d then ![116,424,154,934,910,0,0,990,148,32] else ![114,180,392,918,934,0,0,990,154,32]
  let C : Bool → Fin 10 → ℕ := fun d =>
    if d then ![424,926,950,990,990,0,0,1022,942,0] else ![424,926,950,990,990,0,0,1022,942,0]
  let D : Bool → Fin 10 → ℕ := fun d =>
    if d then ![926,1022,1022,1022,1022,0,0,1022,990,0] else ![950,1022,990,1022,1022,0,0,1022,1022,0]
  let bit := fun (U : Fin 10 → ℕ) (x y : Fin 10) => Nat.testBit (U x) y.val = true
  have chk : ∀ d : Bool, ∀ i j : Fin 10,
      (bit (B d) i j ↔ ∃ z, bit (A d) i z ∧ bit (A d) z j) ∧
      (bit (C d) i j ↔ ∃ z, bit (A d) i z ∧ bit (B d) z j) ∧
      (bit (D d) i j ↔ ∃ z, bit (A d) i z ∧ bit (C d) z j) ∧
      (bit (A d) i j → bit (A (!d)) i j ∨ bit (B (!d)) i j ∧ bit (D (!d)) i j) ∧
      (bit (B d) i j → bit (B (!d)) i j ∨ bit (A (!d)) i j ∧ bit (D (!d)) i j) ∧
      (bit (C d) i j → bit (C (!d)) i j) ∧
      (bit (D d) i j → bit (D (!d)) i j ∨ bit (C (!d)) i j) := by
    decide +kernel
  have sep : (∃ u, bit (A true) 0 u ∧ bit (D true) u 5) ∧
      ¬ (∃ u, bit (A false) 0 u ∧ bit (D false) u 5) := by
    decide +kernel
  let G := fun d => bit (A d)
  have e1 (d i j) : Walk (G d) 1 i j ↔ bit (A d) i j := by simp [Walk,G]
  have e2 (d i j) : Walk (G d) 2 i j ↔ bit (B d) i j := by
    rw [Walk, (chk d i j).1]
    simp only [e1,G]
  have e3 (d i j) : Walk (G d) 3 i j ↔ bit (C d) i j := by
    rw [Walk, (chk d i j).2.1]
    simp only [e2,G]
  have e4 (d i j) : Walk (G d) 4 i j ↔ bit (D d) i j := by
    rw [Walk, (chk d i j).2.2.1]
    simp only [e3,G]
  have e5 (d) : Walk (G d) 5 0 5 ↔ ∃ u, bit (A d) 0 u ∧ bit (D d) u 5 := by
    rw [Walk]
    simp only [e4,G]
  by_contra bad
  apply sep.2
  apply (e5 false).1
  refine (hd 10 (G true) (G false) ?_ 0 5).1 ((e5 true).2 sep.1)
  intro S hs i j
  have h := fun h => bad ⟨S,hs,h⟩
  have step (r : Bool) : query (G r) S i j → query (G (!r)) S i j := by
    rintro ⟨n,hn,p⟩
    have := bounds S hs n hn
    obtain ⟨_,_,_,a',b',c',d'⟩ := chk r i j
    rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega with rfl | rfl | rfl | rfl
    · rcases a' ((e1 r i j).1 p) with ok | ⟨u2,u4⟩
      · exact ⟨1,hn,(e1 _ _ _).2 ok⟩
      by_cases h2 : 2 ∈ S
      · exact ⟨2,h2,(e2 _ _ _).2 u2⟩
      by_cases h4 : 4 ∈ S
      · exact ⟨4,h4,(e4 _ _ _).2 u4⟩
      exact (h (Or.inl ⟨hn,h2,h4⟩)).elim
    · rcases b' ((e2 r i j).1 p) with ok | ⟨u1,u4⟩
      · exact ⟨2,hn,(e2 _ _ _).2 ok⟩
      by_cases h1 : 1 ∈ S
      · exact ⟨1,h1,(e1 _ _ _).2 u1⟩
      by_cases h4 : 4 ∈ S
      · exact ⟨4,h4,(e4 _ _ _).2 u4⟩
      exact (h (Or.inr (Or.inl ⟨hn,h1,h4⟩))).elim
    · exact ⟨3,hn,(e3 _ _ _).2 (c' ((e3 r i j).1 p))⟩
    · rcases d' ((e4 r i j).1 p) with ok | u3
      · exact ⟨4,hn,(e4 _ _ _).2 ok⟩
      by_cases h3 : 3 ∈ S
      · exact ⟨3,h3,(e3 _ _ _).2 u3⟩
      exact (h (Or.inr (Or.inr ⟨hn,h3⟩))).elim
  exact ⟨step true,step false⟩

set_option maxHeartbeats 4000000 in
lemma five_short {Ss : List (List ℕ)}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n < 5) (hd : Determines Ss 5) :
    ∃ S ∈ Ss, (1 ∈ S ∧ 3 ∉ S ∧ 4 ∉ S) ∨ (2 ∈ S ∧ 3 ∉ S ∧ 4 ∉ S) ∨ (4 ∈ S ∧ 1 ∉ S ∧ 2 ∉ S ∧ 3 ∉ S) := by
  let A : Bool → Fin 8 → ℕ := fun d =>
    if d then ![74,140,14,28,32,0,144,22] else ![80,132,142,142,32,0,144,30]
  let B : Bool → Fin 8 → ℕ := fun d =>
    if d then ![156,30,158,62,0,0,54,174] else ![176,158,158,158,0,0,62,174]
  let C : Bool → Fin 8 → ℕ := fun d =>
    if d then ![62,190,190,190,0,0,174,158] else ![62,190,190,190,0,0,174,158]
  let D : Bool → Fin 8 → ℕ := fun d =>
    if d then ![190,190,190,190,0,0,158,190] else ![174,190,190,190,0,0,158,190]
  let bit := fun (U : Fin 8 → ℕ) (x y : Fin 8) => Nat.testBit (U x) y.val = true
  have chk : ∀ d : Bool, ∀ i j : Fin 8,
      (bit (B d) i j ↔ ∃ z, bit (A d) i z ∧ bit (A d) z j) ∧
      (bit (C d) i j ↔ ∃ z, bit (A d) i z ∧ bit (B d) z j) ∧
      (bit (D d) i j ↔ ∃ z, bit (A d) i z ∧ bit (C d) z j) ∧
      (bit (A d) i j → bit (A (!d)) i j ∨ bit (C (!d)) i j ∧ bit (D (!d)) i j) ∧
      (bit (B d) i j → bit (B (!d)) i j ∨ bit (C (!d)) i j ∧ bit (D (!d)) i j) ∧
      (bit (C d) i j → bit (C (!d)) i j) ∧
      (bit (D d) i j → bit (D (!d)) i j ∨ bit (A (!d)) i j ∧ bit (B (!d)) i j ∧ bit (C (!d)) i j) := by
    decide +kernel
  have sep : (∃ u, bit (A true) 0 u ∧ bit (D true) u 5) ∧
      ¬ (∃ u, bit (A false) 0 u ∧ bit (D false) u 5) := by
    decide +kernel
  let G := fun d => bit (A d)
  have e1 (d i j) : Walk (G d) 1 i j ↔ bit (A d) i j := by simp [Walk,G]
  have e2 (d i j) : Walk (G d) 2 i j ↔ bit (B d) i j := by
    rw [Walk, (chk d i j).1]
    simp only [e1,G]
  have e3 (d i j) : Walk (G d) 3 i j ↔ bit (C d) i j := by
    rw [Walk, (chk d i j).2.1]
    simp only [e2,G]
  have e4 (d i j) : Walk (G d) 4 i j ↔ bit (D d) i j := by
    rw [Walk, (chk d i j).2.2.1]
    simp only [e3,G]
  have e5 (d) : Walk (G d) 5 0 5 ↔ ∃ u, bit (A d) 0 u ∧ bit (D d) u 5 := by
    rw [Walk]
    simp only [e4,G]
  by_contra bad
  apply sep.2
  apply (e5 false).1
  refine (hd 8 (G true) (G false) ?_ 0 5).1 ((e5 true).2 sep.1)
  intro S hs i j
  have h := fun h => bad ⟨S,hs,h⟩
  have step (r : Bool) : query (G r) S i j → query (G (!r)) S i j := by
    rintro ⟨n,hn,p⟩
    have := bounds S hs n hn
    obtain ⟨_,_,_,a',b',c',d'⟩ := chk r i j
    rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega with rfl | rfl | rfl | rfl
    · rcases a' ((e1 r i j).1 p) with ok | ⟨u3,u4⟩
      · exact ⟨1,hn,(e1 _ _ _).2 ok⟩
      by_cases h3 : 3 ∈ S
      · exact ⟨3,h3,(e3 _ _ _).2 u3⟩
      by_cases h4 : 4 ∈ S
      · exact ⟨4,h4,(e4 _ _ _).2 u4⟩
      exact (h (Or.inl ⟨hn,h3,h4⟩)).elim
    · rcases b' ((e2 r i j).1 p) with ok | ⟨u3,u4⟩
      · exact ⟨2,hn,(e2 _ _ _).2 ok⟩
      by_cases h3 : 3 ∈ S
      · exact ⟨3,h3,(e3 _ _ _).2 u3⟩
      by_cases h4 : 4 ∈ S
      · exact ⟨4,h4,(e4 _ _ _).2 u4⟩
      exact (h (Or.inr (Or.inl ⟨hn,h3,h4⟩))).elim
    · exact ⟨3,hn,(e3 _ _ _).2 (c' ((e3 r i j).1 p))⟩
    · rcases d' ((e4 r i j).1 p) with ok | ⟨u1,u2,u3⟩
      · exact ⟨4,hn,(e4 _ _ _).2 ok⟩
      by_cases h1 : 1 ∈ S
      · exact ⟨1,h1,(e1 _ _ _).2 u1⟩
      by_cases h2 : 2 ∈ S
      · exact ⟨2,h2,(e2 _ _ _).2 u2⟩
      by_cases h3 : 3 ∈ S
      · exact ⟨3,h3,(e3 _ _ _).2 u3⟩
      exact (h (Or.inr (Or.inr ⟨hn,h1,h2,h3⟩))).elim
  exact ⟨step true,step false⟩


/- Without an odd singleton, the only options at length five are
the two adjacent pairs or a view with lengths one and three. -/
set_option maxHeartbeats 1000000 in
lemma five_odd {Ss : List (List ℕ)}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n < 5) (hd : Determines Ss 5)
    (multi : ∀ S ∈ Ss, ∀ n ∈ S, n%2 = 1 → ∃ l ∈ S, l ≠ n) :
    let pair := fun a b : ℕ => ∃ S ∈ Ss, a ∈ S ∧ b ∈ S ∧ ∀ n ∈ S, n = a ∨ n = b
    pair 1 3 ∨ (pair 1 2 ∧ pair 2 3) := by
  intro pair
  by_contra bad
  obtain ⟨a,b,values,va,vb⟩ : ∃ a b, ((a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2)) ∧
      ¬ pair 1 a ∧ ¬ pair 3 b := by
    by_cases h : pair 1 2
    · refine ⟨3,2,Or.inr ⟨rfl,rfl⟩,fun u => bad (Or.inl u),?_⟩
      rintro ⟨S,hS,h3,h2,hall⟩
      exact bad (Or.inr ⟨h,S,hS,h2,h3,fun i hi => (hall i hi).symm⟩)
    · refine ⟨2,1,Or.inl ⟨rfl,rfl⟩,h,?_⟩
      rintro ⟨S,hS,h3,h1,hall⟩
      exact bad (Or.inl ⟨S,hS,h1,h3,fun i hi => (hall i hi).symm⟩)
  let B := fun x y : ℕ => 1 ≤ y ∧ y < 5 ∧ y ≠ x ∧
    ((x = 1 ∧ y ≠ a) ∨ (x = 3 ∧ y ≠ b))
  have alt (S) (hS : S ∈ Ss) (n) (hn : n ∈ S) (ho : n%2 = 1) : ∃ l ∈ S, B n l := by
    have := bounds S hS n hn
    obtain ⟨l,hl,ne⟩ := multi S hS n hn ho
    have := bounds S hS l hl
    by_contra! absent
    have hne := absent l hl
    unfold B at hne
    rcases show n = 1 ∨ n = 3 by omega with rfl | rfl
    · apply va
      exact ⟨S,hS,hn,(show l = a by omega) ▸ hl,fun i hi => by
        have h := absent i hi; unfold B at h; have := bounds S hS i hi; omega⟩
    · apply vb
      exact ⟨S,hS,hn,(show l = b by omega) ▸ hl,fun i hi => by
        have h := absent i hi; unfold B at h; have := bounds S hS i hi; omega⟩
  refine heights_negative (fun S hS n hn => (bounds S hS n hn).1)
    (odd_cost (k := 5) rfl B alt ?_) hd
  rintro ⟨L,h₀,h₁,h₂,h₃⟩
  rcases L with _ | ⟨v,_ | ⟨w,_ | ⟨x,_ | ⟨y,u⟩⟩⟩⟩
  · exact h₀ rfl
  all_goals simp only [List.forall_mem_cons,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,B] at h₁ h₂ h₃
  all_goals omega


/- Small path deductions. Link concatenates walks. The remaining
hypotheses apply each view equation between an arbitrary prefix u
and suffix v. A digit in the name of a hypothesis denotes a length. -/

set_option maxHeartbeats 2000000 in
lemma cube_13 {X : Type} (P : List Bool → X → X → Prop)
    (link : ∀ u v x y z, P u x y → P v y z → P (u ++ v) x z)
    (h3 : ∀ u v x y,
      (P (u ++ [true,true,true] ++ v) x y) ↔
      (P (u ++ [false,false,false] ++ v) x y))
    (h12 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false] ++ v) x y))
    (h13 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false,false] ++ v) x y))
    (x0 x2 x5 : X)
    (p02 : P [true,true] x0 x2)
    (p25 : P [true,true,true] x2 x5)
    : P [false,false,false,false,false] x0 x5 := by
  have a0 := h3 [] [] x2 x5
  have a1 := h3 [] [false,false] x0 x5
  have a2 := h3 [false,false] [] x0 x5
  have a3 := h12 [] [] x0 x2
  have a4 := h12 [true] [] x2 x5
  have a5 := h12 [] [false,false] x2 x5
  have a6 := h13 [] [] x0 x2
  have a7 := h13 [] [false] x2 x5
  have a8 := link [true] [true,true,false,false] x0 x2 x5
  have a9 := link [false] [false,false,false,false] x0 x2 x5
  have a10 := link [true,true] [true,false,false] x0 x2 x5
  have a11 := link [false,false] [true,true,true] x0 x2 x5
  have a12 := link [true,true,true] [false,false] x0 x2 x5
  clear link h3 h12 h13
  simp only [List.cons_append,List.nil_append] at *
  grind only

set_option maxHeartbeats 2000000 in
lemma quart_12 {X : Type} (P : List Bool → X → X → Prop)
    (link : ∀ u v x y z, P u x y → P v y z → P (u ++ v) x z)
    (h4 : ∀ u v x y,
      (P (u ++ [true,true,true,true] ++ v) x y) ↔
      (P (u ++ [false,false,false,false] ++ v) x y))
    (h12 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false] ++ v) x y))
    (h13 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false,false] ++ v) x y))
    (x0 x1 x5 : X)
    (p01 : P [true] x0 x1)
    (p15 : P [true,true,true,true] x1 x5)
    : P [false,false,false,false,false] x0 x5 := by
  have a0 := h4 [] [] x1 x5
  have a1 := h4 [] [false] x0 x5
  have a2 := h4 [false] [] x0 x5
  have a3 := h12 [] [] x0 x1
  have a4 := h12 [] [false] x1 x5
  have a5 := h13 [] [] x0 x1
  have a6 := h13 [] [false] x1 x5
  have a7 := link [true] [true,true,true,false] x0 x1 x5
  have a8 := link [false] [true,true,true,true] x0 x1 x5
  have a9 := link [false,false] [false,false,false] x0 x1 x5
  have a10 := link [false,false,false] [false,false] x0 x1 x5
  clear link h4 h12 h13
  simp only [List.cons_append,List.nil_append] at *
  grind only

set_option maxHeartbeats 2000000 in
lemma quart_23 {X : Type} (P : List Bool → X → X → Prop)
    (link : ∀ u v x y z, P u x y → P v y z → P (u ++ v) x z)
    (h4 : ∀ u v x y,
      (P (u ++ [true,true,true,true] ++ v) x y) ↔
      (P (u ++ [false,false,false,false] ++ v) x y))
    (h13 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false,false] ++ v) x y))
    (h23 : ∀ u v x y,
      (P (u ++ [true,true] ++ v) x y ∨ P (u ++ [true,true,true] ++ v) x y) ↔
      (P (u ++ [false,false] ++ v) x y ∨ P (u ++ [false,false,false] ++ v) x y))
    (x0 x1 x5 : X)
    (p01 : P [true] x0 x1)
    (p15 : P [true,true,true,true] x1 x5)
    : P [false,false,false,false,false] x0 x5 := by
  have a0 := h4 [] [] x1 x5
  have a1 := h4 [] [false] x0 x5
  have a2 := h4 [false] [] x0 x5
  have a3 := h13 [] [] x0 x1
  have a4 := h13 [] [false] x1 x5
  have a5 := h23 [] [] x0 x1
  have a6 := h23 [] [false] x1 x5
  have a7 := link [true] [true,true,true,false] x0 x1 x5
  have a8 := link [false] [true,true,true,true] x0 x1 x5
  have a9 := link [true,true] [true,true,false] x0 x1 x5
  have a10 := link [true,true,true] [true,false] x0 x1 x5
  clear link h4 h13 h23
  simp only [List.cons_append,List.nil_append] at *
  grind only

set_option maxHeartbeats 2000000 in
lemma cube_34 {X : Type} (P : List Bool → X → X → Prop)
    (link : ∀ u v x y z, P u x y → P v y z → P (u ++ v) x z)
    (h3 : ∀ u v x y,
      (P (u ++ [true,true,true] ++ v) x y) ↔
      (P (u ++ [false,false,false] ++ v) x y))
    (h12 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false] ++ v) x y))
    (h124 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true] ++ v) x y ∨ P (u ++ [true,true,true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false] ++ v) x y ∨ P (u ++ [false,false,false,false] ++ v) x y))
    (h34 : ∀ u v x y,
      (P (u ++ [true,true,true] ++ v) x y ∨ P (u ++ [true,true,true,true] ++ v) x y) ↔
      (P (u ++ [false,false,false] ++ v) x y ∨ P (u ++ [false,false,false,false] ++ v) x y))
    (x0 x2 x3 x4 x5 : X)
    (p02 : P [true,true] x0 x2)
    (p23 : P [false] x2 x3)
    (p34 : P [false] x3 x4)
    (p45 : P [false] x4 x5)
    : P [false,false,false,false,false] x0 x5 := by
  have a0 := h3 [] [] x0 x4
  have a1 := h3 [] [] x2 x5
  have a2 := h3 [] [] x4 x5
  have a3 := h3 [] [true] x0 x4
  have a4 := h3 [true] [] x0 x4
  have a5 := h3 [] [false] x4 x5
  have a6 := h3 [] [false,false] x0 x5
  have a7 := h3 [false] [false] x0 x5
  have a8 := h3 [false,false] [] x0 x5
  have a9 := h12 [] [] x0 x2
  have a10 := h12 [] [] x0 x4
  have a11 := h12 [] [] x2 x3
  have a12 := h12 [] [] x2 x4
  have a13 := h12 [] [] x2 x5
  have a14 := h12 [] [] x3 x4
  have a15 := h12 [] [] x3 x5
  have a16 := h12 [] [] x4 x5
  have a17 := h12 [] [true] x0 x2
  have a18 := h12 [] [true] x0 x3
  have a19 := h12 [] [true] x0 x4
  have a20 := h12 [true] [] x0 x2
  have a21 := h12 [true] [] x2 x5
  have a22 := h12 [true] [] x4 x5
  have a23 := h12 [] [false] x0 x3
  have a24 := h12 [] [true,true] x0 x2
  have a25 := h12 [true,true] [] x0 x3
  have a26 := h12 [true,true] [] x4 x5
  have a27 := h12 [true] [false] x0 x2
  have a28 := h12 [true] [false] x4 x5
  have a29 := h12 [] [false,true] x0 x4
  have a30 := h12 [false] [true] x0 x4
  have a31 := h12 [] [false,false] x0 x4
  have a32 := h12 [false,false] [] x0 x2
  have a33 := h12 [false,false] [] x0 x3
  have a34 := h124 [] [] x0 x4
  have a35 := h124 [] [] x2 x5
  have a36 := h34 [] [] x0 x2
  have a37 := h34 [] [] x0 x3
  have a38 := h34 [] [] x4 x5
  have a39 := link [true,true] [false] x0 x2 x3
  have a40 := link [false] [true,true,true] x0 x2 x4
  have a41 := link [true,true] [true,true] x0 x2 x4
  have a42 := link [true,false] [false,false] x0 x2 x4
  have a43 := link [false,true] [true] x0 x2 x4
  have a44 := link [false,false] [false,false] x0 x2 x4
  have a45 := link [true,true,true] [true] x0 x2 x4
  have a46 := link [true,true,false] [true] x0 x2 x4
  have a47 := link [false,false,false] [true] x0 x2 x4
  have a48 := link [false] [false,false,false,false] x0 x2 x5
  have a49 := link [true,true] [true,false,false] x0 x2 x5
  have a50 := link [false,true,true] [true,false] x0 x2 x5
  have a51 := link [false,false,true] [true,true] x0 x2 x5
  have a52 := link [true,true,true,false] [false] x0 x2 x5
  have a53 := link [false,false,true,true] [true] x0 x2 x5
  have a54 := link [true,true] [true,true] x0 x3 x4
  have a55 := link [true,true,true] [false] x0 x3 x4
  have a56 := link [true,true,false] [false] x0 x3 x4
  have a57 := link [false,false,false] [false] x0 x3 x4
  have a58 := link [false,false] [true,true,true] x0 x3 x5
  have a59 := link [false,false,true,true] [true] x0 x3 x5
  have a60 := link [true] [true,true,false,false] x0 x4 x5
  have a61 := link [false] [false,false,false,false] x0 x4 x5
  have a62 := link [true,true] [true,false,false] x0 x4 x5
  have a63 := link [false,true] [true,true,false] x0 x4 x5
  have a64 := link [false,false] [false,false,false] x0 x4 x5
  have a65 := link [false,true,true] [true,false] x0 x4 x5
  have a66 := link [false,false,true] [true,true] x0 x4 x5
  have a67 := link [true,true,true,false] [false] x0 x4 x5
  have a68 := link [false,true,true,true] [false] x0 x4 x5
  have a69 := link [false,false,false,false] [false] x0 x4 x5
  have a70 := link [true] [false] x2 x3 x4
  have a71 := link [false] [false] x2 x3 x4
  have a72 := link [true,true] [true] x2 x3 x4
  have a73 := link [true,true] [true,true] x2 x3 x5
  have a74 := link [true,false] [false] x2 x4 x5
  have a75 := link [false,false] [false] x2 x4 x5
  have a76 := link [false] [false] x3 x4 x5
  have a77 := link [true,true] [true] x3 x4 x5
  clear link h3 h12 h124 h34
  simp only [List.cons_append,List.nil_append] at *
  grind only

set_option maxHeartbeats 2000000 in
lemma cube_134 {X : Type} (P : List Bool → X → X → Prop)
    (link : ∀ u v x y z, P u x y → P v y z → P (u ++ v) x z)
    (h3 : ∀ u v x y,
      (P (u ++ [true,true,true] ++ v) x y) ↔
      (P (u ++ [false,false,false] ++ v) x y))
    (h12 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false] ++ v) x y))
    (h124 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true] ++ v) x y ∨ P (u ++ [true,true,true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false] ++ v) x y ∨ P (u ++ [false,false,false,false] ++ v) x y))
    (h134 : ∀ u v x y,
      (P (u ++ [true] ++ v) x y ∨ P (u ++ [true,true,true] ++ v) x y ∨ P (u ++ [true,true,true,true] ++ v) x y) ↔
      (P (u ++ [false] ++ v) x y ∨ P (u ++ [false,false,false] ++ v) x y ∨ P (u ++ [false,false,false,false] ++ v) x y))
    (x0 x2 x3 x4 x5 : X)
    (p02 : P [true,true] x0 x2)
    (p23 : P [false] x2 x3)
    (p34 : P [false] x3 x4)
    (p45 : P [false] x4 x5)
    : P [false,false,false,false,false] x0 x5 := by
  have a0 := h3 [] [] x0 x4
  have a1 := h3 [] [] x2 x5
  have a2 := h3 [] [] x4 x5
  have a3 := h3 [] [true] x0 x4
  have a4 := h3 [] [false,false] x0 x5
  have a5 := h3 [false] [false] x0 x5
  have a6 := h3 [false,false] [] x0 x5
  have a7 := h12 [] [] x0 x2
  have a8 := h12 [] [] x0 x4
  have a9 := h12 [] [] x2 x3
  have a10 := h12 [] [] x2 x4
  have a11 := h12 [] [] x2 x5
  have a12 := h12 [] [] x3 x4
  have a13 := h12 [] [] x3 x5
  have a14 := h12 [] [] x4 x5
  have a15 := h12 [] [true] x0 x2
  have a16 := h12 [] [true] x0 x3
  have a17 := h12 [] [true] x0 x4
  have a18 := h12 [true] [] x0 x2
  have a19 := h12 [true] [] x2 x5
  have a20 := h12 [true] [] x4 x5
  have a21 := h12 [] [false] x0 x3
  have a22 := h12 [] [false] x2 x4
  have a23 := h12 [] [false] x4 x5
  have a24 := h12 [] [true,true] x0 x2
  have a25 := h12 [true,true] [] x0 x3
  have a26 := h12 [true,true] [] x4 x5
  have a27 := h12 [true] [false] x0 x2
  have a28 := h12 [true] [false] x4 x5
  have a29 := h12 [] [false,true] x0 x4
  have a30 := h12 [false] [true] x0 x4
  have a31 := h12 [] [false,false] x0 x4
  have a32 := h12 [false,false] [] x0 x3
  have a33 := h124 [] [] x0 x4
  have a34 := h124 [] [] x2 x5
  have a35 := h134 [] [] x0 x2
  have a36 := h134 [] [] x0 x3
  have a37 := h134 [] [] x4 x5
  have a38 := link [true,true] [false] x0 x2 x3
  have a39 := link [true] [true,true,false] x0 x2 x4
  have a40 := link [false] [true,true,true] x0 x2 x4
  have a41 := link [true,true] [true,true] x0 x2 x4
  have a42 := link [true,false] [true] x0 x2 x4
  have a43 := link [false,true] [true] x0 x2 x4
  have a44 := link [false,false] [false,false] x0 x2 x4
  have a45 := link [true,true,true] [true] x0 x2 x4
  have a46 := link [true,true,false] [true] x0 x2 x4
  have a47 := link [false] [false,false,false,false] x0 x2 x5
  have a48 := link [true,true] [true,false,false] x0 x2 x5
  have a49 := link [false,true,true] [true,false] x0 x2 x5
  have a50 := link [false,false,true] [true,true] x0 x2 x5
  have a51 := link [true,true,true,false] [false] x0 x2 x5
  have a52 := link [false,false,true,true] [true] x0 x2 x5
  have a53 := link [false] [false] x0 x3 x4
  have a54 := link [true,true] [true,true] x0 x3 x4
  have a55 := link [true,true,true] [false] x0 x3 x4
  have a56 := link [true,true,false] [false] x0 x3 x4
  have a57 := link [false,false,false] [false] x0 x3 x4
  have a58 := link [false,false] [true,true,true] x0 x3 x5
  have a59 := link [false,false,true,true] [true] x0 x3 x5
  have a60 := link [true] [true,true,false,false] x0 x4 x5
  have a61 := link [false] [true,true,true,false] x0 x4 x5
  have a62 := link [true,true] [true,false,false] x0 x4 x5
  have a63 := link [false,true] [true,true,false] x0 x4 x5
  have a64 := link [false,false] [false,false,false] x0 x4 x5
  have a65 := link [false,true,true] [true,false] x0 x4 x5
  have a66 := link [false,false,true] [true,true] x0 x4 x5
  have a67 := link [false,false,false] [false,false] x0 x4 x5
  have a68 := link [true,true,true,false] [false] x0 x4 x5
  have a69 := link [false,true,true,true] [false] x0 x4 x5
  have a70 := link [false,false,false,false] [false] x0 x4 x5
  have a71 := link [true] [false] x2 x3 x4
  have a72 := link [false] [false] x2 x3 x4
  have a73 := link [true,true] [true] x2 x3 x4
  have a74 := link [true,true] [true,true] x2 x3 x5
  have a75 := link [true,false] [false] x2 x4 x5
  have a76 := link [false,false] [false] x2 x4 x5
  have a77 := link [false] [false] x3 x4 x5
  have a78 := link [true,true] [true] x3 x4 x5
  clear link h3 h12 h124 h134
  simp only [List.cons_append,List.nil_append] at *
  grind only


lemma word_rules {X : Type} (R : Bool → SetRel X X) :
    let P := fun (w : List Bool) (x y : X) =>
      x ∈ w.foldr (fun d a => (R d).preimage a) {y}
    (∀ u v x y z, P u x y → P v y z → P (u ++ v) x z) ∧
    ∀ S : List ℕ, (∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔ ∃ n ∈ S, x ∈ (R false).preimage^[n] {y}) →
    ∀ u v x y, (∃ n ∈ S, P (u ++ List.replicate n true ++ v) x y) ↔
      ∃ n ∈ S, P (u ++ List.replicate n false ++ v) x y := by
  intro P
  have cat (u v : List Bool) (x z : X) : P (u ++ v) x z ↔ ∃ y, P u x y ∧ P v y z := by
    induction u generalizing x with
    | nil => change P v x z ↔ ∃ y, x = y ∧ P v y z; simp
    | cons d u ih =>
      have step (w : List Bool) (x y : X) :
          P (d :: w) x y ↔ ∃ z, P w z y ∧ (x,z) ∈ R d := SetRel.mem_preimage
      rw [List.cons_append,step]
      simp only [step,ih]
      exact ⟨fun ⟨z,⟨y,h,g⟩,f⟩ => ⟨y,⟨z,h,f⟩,g⟩,
        fun ⟨y,⟨z,h,f⟩,g⟩ => ⟨z,⟨y,h,g⟩,f⟩⟩
  refine ⟨fun u v x y z h g => (cat u v x z).mpr ⟨y,h,g⟩,?_⟩
  intro S same u v x y
  have mid (d : Bool) :
      (∃ n ∈ S, P (u ++ List.replicate n d ++ v) x y) ↔
      ∃ a b, P u x a ∧ P v b y ∧ ∃ n ∈ S, a ∈ (R d).preimage^[n] {b} := by
    have eq (n a b) : P (List.replicate n d) a b ↔ a ∈ (R d).preimage^[n] {b} := by
      simp only [P, repeat_pre]
    simp only [cat,eq]
    exact ⟨fun ⟨n,hn,b,⟨a,h,g⟩,f⟩ => ⟨a,b,h,f,n,hn,g⟩,
      fun ⟨a,b,h,f,n,hn,g⟩ => ⟨n,hn,b,⟨a,h,g⟩,f⟩⟩
  rw [mid,mid]
  simp only [same]

/- Sufficient view conditions on an arbitrary carrier. -/
lemma word_five {X : Type} (R : Bool → SetRel X X) :
    let V := fun S : List ℕ => ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      ∃ n ∈ S, x ∈ (R false).preimage^[n] {y}
    ((V [3] ∧ V [1,2] ∧ (V [1,3] ∨ V [1,2,4] ∧ (V [3,4] ∨ V [1,3,4]))) ∨
      (V [4] ∧ V [1,3] ∧ (V [1,2] ∨ V [2,3]))) →
    ∀ s t, s ∈ (R true).preimage^[5] {t} → s ∈ (R false).preimage^[5] {t} := by
  intro V h s t ht
  let P := fun (w : List Bool) (x y : X) =>
      x ∈ w.foldr (fun d a => (R d).preimage a) {y}
  obtain ⟨link,turn⟩ := word_rules R
  change ∀ u v x y z, P u x y → P v y z → P (u ++ v) x z at link
  change ∀ S, V S → ∀ u v x y,
    (∃ n ∈ S, P (u ++ List.replicate n true ++ v) x y) ↔
    (∃ n ∈ S, P (u ++ List.replicate n false ++ v) x y) at turn
  have one (d : Bool) (n x y) : P (List.replicate n d) x y ↔ x ∈ (R d).preimage^[n] {y} := by
    simp only [P,repeat_pre]
  rw [← one]
  rcases h with ⟨h3,h12,h⟩ | ⟨h4,h13,h⟩
  · obtain ⟨x,hx,hy⟩ := (pre_plus _ 2 3 _ _).mp ht
    have a := turn _ h3
    have b := turn _ h12
    have f : x ∈ (R false).preimage^[3] {t} := by
      obtain ⟨n,hn,hw⟩ := (h3 x t).mp ⟨3, by simp,hy⟩
      rwa [List.mem_singleton.mp hn] at hw
    rw [← one] at hx hy
    simp [-List.append_assoc] at a b
    rcases h with h13 | ⟨h124,h⟩
    · have c := turn _ h13
      simp [-List.append_assoc] at c
      exact cube_13 P link a b c s x t hx hy
    obtain ⟨y,h₁,h'⟩ := (pre_plus _ 1 2 _ _).mp f
    obtain ⟨z,h₂,h₃⟩ := (pre_plus _ 1 1 _ _).mp h'
    rw [← one] at h₁ h₂ h₃
    have c := turn _ h124
    simp [-List.append_assoc] at c
    rcases h with h34 | h134
    · have d := turn _ h34
      simp [-List.append_assoc] at d
      exact cube_34 P link a b c d s x y z t hx h₁ h₂ h₃
    · have d := turn _ h134
      simp [-List.append_assoc] at d
      exact cube_134 P link a b c d s x y z t hx h₁ h₂ h₃
  · obtain ⟨x,hx,hy⟩ := (pre_plus _ 1 4 _ _).mp ht
    rw [← one] at hx hy
    have a := turn _ h4
    have b := turn _ h13
    simp [-List.append_assoc] at a b
    rcases h with h12 | h23
    · have c := turn _ h12
      simp [-List.append_assoc] at c
      exact quart_12 P link a c b s x t hx hy
    · have c := turn _ h23
      simp [-List.append_assoc] at c
      exact quart_23 P link a b c s x t hx hy


lemma five_pack {X : Type} {Ss : List (List ℕ)}
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) :
    let V := fun S : List ℕ => ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      ∃ n ∈ S, x ∈ (R false).preimage^[n] {y}
    let pair := fun a b : ℕ => ∃ S ∈ Ss, a ∈ S ∧ b ∈ S ∧ ∀ n ∈ S, n = a ∨ n = b
    let sing := fun a : ℕ => ∃ S ∈ Ss, a ∈ S ∧ ∀ n ∈ S, n = a
    (∀ T, (∀ n ∈ T, ∃ S ∈ Ss, n ∈ S ∧ ∀ i ∈ S, i ∈ T) → V T) ∧
    (∀ a b, pair a b → V [a,b]) ∧ ∀ a, sing a → V [a] := by
  intro V pair sing
  have pack (T : List ℕ) (h : ∀ n ∈ T, ∃ S ∈ Ss, n ∈ S ∧ ∀ i ∈ S, i ∈ T) : V T := by
    intro x y
    have step (d : Bool) (n) (hn : n ∈ T) (hw : x ∈ (R d).preimage^[n] {y}) :
        ∃ i ∈ T, x ∈ (R (!d)).preimage^[i] {y} := by
      obtain ⟨S,hS,hs,hsub⟩ := h n hn
      have opp : ∃ i ∈ S, x ∈ (R (!d)).preimage^[i] {y} := by
        cases d
        · exact (hv _ hS x y).mpr ⟨n,hs,hw⟩
        · exact (hv _ hS x y).mp ⟨n,hs,hw⟩
      obtain ⟨i,hi,h'⟩ := opp
      exact ⟨i,hsub i hi,h'⟩
    exact ⟨fun ⟨n,hn,p⟩ => step true n hn p,fun ⟨n,hn,p⟩ => step false n hn p⟩
  refine ⟨pack,?_,?_⟩
  · rintro a b ⟨S,hS,ha,hb,h⟩
    apply pack
    intro n hn
    refine ⟨S,hS,?_,fun i hi => by simpa using h i hi⟩
    simp at hn
    rcases hn with rfl | rfl <;> assumption
  · rintro a ⟨S,hS,ha,h⟩
    apply pack
    intro n hn
    obtain rfl := List.mem_singleton.mp hn
    exact ⟨S,hS,ha,fun i hi => by simp [h i hi]⟩

/- On the remaining length-five instances the three finite obstructions
and the odd cost test force one of the path deductions above. -/
set_option maxHeartbeats 1500000 in
lemma five_lift {Ss : List (List ℕ)}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n < 5) (hd : Determines Ss 5)
    (miss : ¬ ∀ p, 1 ≤ p → p ≤ 2 → ∃ S ∈ Ss, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n = p ∨ n = p+1)
    (R : Bool → SetRel ℕ ℕ)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (hit : 0 ∈ (R true).preimage^[5] {1}) (fail : 0 ∉ (R false).preimage^[5] {1}) : False := by
  let V := fun S : List ℕ => ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      ∃ n ∈ S, x ∈ (R false).preimage^[n] {y}
  let pair := fun a b : ℕ => ∃ S ∈ Ss, a ∈ S ∧ b ∈ S ∧ ∀ n ∈ S, n = a ∨ n = b
  let sing := fun a : ℕ => ∃ S ∈ Ss, a ∈ S ∧ ∀ n ∈ S, n = a
  have pos := fun S hS n hn => (bounds S hS n hn).1
  obtain ⟨pack,vp,vs⟩ := five_pack R hv
  obtain ⟨g,ne,c⟩ := cut_by_singletons R hv hit fail
  have ce (a) (ha : sing a) (i) (hi : i+a ≤ 5) : g i = g (i+a) := by
    obtain ⟨S,hS,h,he⟩ := ha
    exact c S hS a h he i hi
  have no1 (h : sing 1) : False :=
    ne ((ce 1 h 0 (by decide)).trans ((ce 1 h 1 (by decide)).trans
      ((ce 1 h 2 (by decide)).trans ((ce 1 h 3 (by decide)).trans (ce 1 h 4 le_rfl)))))
  have not_adj (a : pair 1 2) (b : pair 2 3) : False := by
    apply miss
    intro p hp h
    rcases show p = 1 ∨ p = 2 by omega with rfl | rfl
    · exact a
    · exact b
  have off (S : List ℕ) (i : ℕ) (hi : i ∈ S) (a : ℕ) (ha : a ∉ S) : i ≠ a :=
    fun e => ha (e ▸ hi)
  have force (a b) (h : ¬ sing a) (S) (hS : S ∈ Ss) (ha : a ∈ S)
      (sub : ∀ i ∈ S, i = a ∨ i = b) : pair a b := by
    by_cases t : b ∈ S
    · exact ⟨S,hS,ha,t,sub⟩
    exact (h ⟨S,hS,ha,fun i hi => (sub i hi).resolve_right (off S i hi b t)⟩).elim
  have rev (a b) : pair a b → pair b a := by
    rintro ⟨S,hS,u,v,w⟩
    exact ⟨S,hS,v,u,fun n hn => (w n hn).symm⟩
  apply fail
  refine word_five R ?_ 0 1 hit
  by_cases h3 : sing 3
  · have no2 (h : sing 2) : False := ne ((ce 3 h3 0 (by decide)).trans (ce 2 h 3 le_rfl))
    have no4 (h : sing 4) : False :=
      ne ((ce 4 h 0 (by decide)).trans ((ce 3 h3 1 (by decide)).symm.trans (ce 4 h 1 le_rfl)))
    have h12 : pair 1 2 := by
      obtain ⟨S,hS,p⟩ := five_short bounds hd
      rcases p with ⟨h,a,b⟩ | ⟨h,a,b⟩ | ⟨h,a,b,d⟩
      · exact force 1 2 no1 S hS h fun i hi => by
          have := bounds S hS i hi; have := off S i hi 3 a; have := off S i hi 4 b; omega
      · exact rev _ _ (force 2 1 no2 S hS h fun i hi => by
          have := bounds S hS i hi; have := off S i hi 3 a; have := off S i hi 4 b; omega)
      · apply False.elim
        apply no4
        refine ⟨S,hS,h,fun i hi => ?_⟩
        have := bounds S hS i hi
        have := off S i hi 1 a; have := off S i hi 2 b; have := off S i hi 3 d; omega
    refine Or.inl ⟨vs 3 h3,vp 1 2 h12,?_⟩
    by_cases h13 : pair 1 3
    · exact Or.inl (vp _ _ h13)
    have has4 (S) (hS : S ∈ Ss) (a : 1 ∈ S) (b : 2 ∉ S) : 4 ∈ S := by
      by_contra d
      exact h13 (force 1 3 no1 S hS a fun i hi => by
        have := bounds S hS i hi; have := off S i hi 2 b; have := off S i hi 4 d; omega)
    have has1 (S) (hS : S ∈ Ss) (a : 2 ∈ S) (d : 4 ∉ S) : 1 ∈ S := by
      by_contra b
      exact not_adj h12 (force 2 3 no2 S hS a fun i hi => by
        have := bounds S hS i hi; have := off S i hi 1 b; have := off S i hi 4 d; omega)
    right
    constructor
    · obtain ⟨S,hS,p⟩ := five_right bounds hd
      obtain ⟨h,b⟩ : 4 ∈ S ∧ 3 ∉ S := (p.resolve_left
        (fun ⟨a,b,d⟩ => d (has4 S hS a b))).resolve_left (fun ⟨a,b,d⟩ => b (has1 S hS a d))
      obtain ⟨T,hT,a,t,u⟩ := h12
      apply pack
      intro n hn
      have sub (i) (hi : i ∈ T) : i ∈ [1,2,4] := by simp; have := u i hi; omega
      simp at hn
      rcases hn with rfl | rfl | rfl
      · exact ⟨T,hT,a,sub⟩
      · exact ⟨T,hT,t,sub⟩
      · exact ⟨S,hS,h,fun i hi => by
          simp; have := bounds S hS i hi; have := off S i hi 3 b; omega⟩
    · obtain ⟨S,hS,p⟩ := five_left bounds hd
      obtain ⟨h,b⟩ : 4 ∈ S ∧ 2 ∉ S := by
        rcases p with ⟨a,b⟩ | ⟨a,b,d⟩ | q
        · exact ⟨has4 S hS a b,b⟩
        · exact (b (has1 S hS a d)).elim
        · exact q
      by_cases a : 1 ∈ S
      · right
        obtain ⟨T,hT,t,u⟩ := h3
        have sub (i) (hi : i ∈ S) : i ∈ [1,3,4] := by
          simp; have := bounds S hS i hi; have := off S i hi 2 b; omega
        apply pack
        intro n hn
        simp at hn
        rcases hn with rfl | rfl | rfl
        · exact ⟨S,hS,a,sub⟩
        · exact ⟨T,hT,t,fun i hi => by simp [u i hi]⟩
        · exact ⟨S,hS,h,sub⟩
      · exact Or.inl (vp 3 4 (rev _ _ (force 4 3 no4 S hS h fun i hi => by
          have := bounds S hS i hi; have := off S i hi 1 a; have := off S i hi 2 b; omega)))
  · have multi (S) (hS : S ∈ Ss) (n) (hn : n ∈ S) (ho : n%2 = 1) : ∃ l ∈ S, l ≠ n := by
      by_contra! h
      have := bounds S hS n hn
      rcases show n = 1 ∨ n = 3 by omega with rfl | rfl
      · exact no1 ⟨S,hS,hn,h⟩
      · exact h3 ⟨S,hS,hn,h⟩
    have h13 : pair 1 3 := (five_odd bounds hd multi).resolve_right fun h => not_adj h.1 h.2
    refine Or.inr ⟨?_,vp 1 3 h13,?_⟩
    · obtain ⟨S,hS,n,hn,_,h⟩ := needs_singleton pos (k := 5) (by decide) hd
      have := bounds S hS n hn
      rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega with rfl | rfl | rfl | rfl
      · exact (no1 ⟨S,hS,hn,h⟩).elim
      · have ee := even_swap R hv ⟨S,hS,hn,h⟩
        intro x y
        simp only [List.mem_singleton,exists_eq_left]
        exact ⟨ee true false 4 rfl x y,ee false true 4 rfl x y⟩
      · exact (h3 ⟨S,hS,hn,h⟩).elim
      · exact vs 4 ⟨S,hS,hn,h⟩
    · obtain ⟨S,hS,n,hn,ho,f,g'⟩ := phase_barrier pos rfl hd
      have sub (i) (hi : i ∈ S) : i = n ∨ i = 2 := by
        have := bounds S hS i hi
        have := bounds S hS n hn
        have := f i hi; have := g' i hi; omega
      have := bounds S hS n hn
      rcases show n = 1 ∨ n = 3 by omega with rfl | rfl
      · exact Or.inl (vp 1 2 (force 1 2 no1 S hS hn sub))
      · exact Or.inr (vp 2 3 (rev _ _ (force 3 2 h3 S hS hn sub)))


/- Use the largest possible boundary thickness. If finite transfer
fails, some view with a length at least two must fit strictly inside. -/
lemma active_width {X : Type} {Ss : List (List ℕ)} {k : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k)
    (hk : 1 ≤ k) (hd : Determines Ss k)
    (R : Bool → SetRel X X) (s t : X) (same : ∀ S ∈ Ss, ∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t}) :
    ∃ p, 1 ≤ p ∧ (∀ S ∈ Ss, ∀ n ∈ S, n < p → ∀ i ∈ S, i = n) ∧
      (∃ S ∈ Ss, p ∈ S ∧ ∃ i ∈ S, i ≠ p) ∧
      (∃ S ∈ Ss, (∀ l ∈ S, 2*p+l ≤ k) ∧ ∃ n ∈ S, 2 ≤ n) := by
  classical
  let stop := fun p => (k+1)/2 = p ∨ ∃ S ∈ Ss, p ∈ S ∧ ∃ i ∈ S, i ≠ p
  have h : ∃ p, stop p := ⟨_,Or.inl rfl⟩
  let p := Nat.find h
  have spec : stop p := Nat.find_spec h
  have le (n) (hn : stop n) : p ≤ n := Nat.find_min' h hn
  have hp : 1 ≤ p := by
    rcases spec with e | ⟨S,hS,hp,_⟩
    · omega
    · exact (bounds S hS p hp).1
  have lo (S) (hS : S ∈ Ss) (n) (hn : n ∈ S) (hlt : n < p) (i) (hi : i ∈ S) : i = n := by
    by_contra e
    exact hlt.not_ge (le n (Or.inr ⟨S,hS,hn,i,hi,e⟩))
  have act : ∃ S ∈ Ss, (∀ l ∈ S, 2*p+l ≤ k) ∧ ∃ n ∈ S, 2 ≤ n := by
    by_contra absent
    have := le _ (Or.inl rfl)
    refine valley_finite bounds hp (by omega) lo R s t (fun _ => 0) (L := 0) (fun _ => le_rfl) same yes no ?_ hd
    intro S hS short
    refine ⟨{Set.univ},Set.finite_singleton _,?_⟩
    intro x y _
    exact ⟨Set.univ,Set.mem_singleton _,Set.mem_univ _,fun z _ ⟨_,m,_,_,_,h,ge,_⟩ =>
      absent ⟨S,hS,short,m,h,ge⟩⟩
  refine ⟨p,hp,lo,Or.resolve_left spec ?_,act⟩
  obtain ⟨S,hS,short,n,hn,ge⟩ := act
  have := short n hn
  omega


/- Arithmetic on a finite period. Closure in just one direction
under a family of translations of gcd one already gives everything. -/
lemma periodic_mod {X : Type} {f : ℤ → X} {d : ℤ} (per : Function.Periodic f d)
    (z : ℤ) : f (z % d) = f z := by
  have h := per.int_mul (z / d) (z % d)
  rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at h
  exact h.symm

lemma cyclic_back {d : ℕ} (pos : 0 < d) (P : ℤ → Prop)
    (per : Function.Periodic P d) (s : ℤ) (push : ∀ x, P x → P (x+s)) :
    Function.Periodic P s := by
  have many (x) (n : ℕ) (hx : P x) : P (x+n*s) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact push _ ih
  intro x
  apply propext
  refine ⟨fun hx => ?_,push x⟩
  have t := many _ (d-1) hx
  rw [Nat.cast_sub pos, Nat.cast_one,
    show x+s+((d:ℤ)-1)*s=x+s*d by ring] at t
  exact (per.int_mul s x).mp t

lemma primitive_period {Ss : List (List ℕ)}
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (P : ℤ → Prop) (zero : P 0) {d : ℕ} (pos : 0 < d)
    (per : Function.Periodic P d)
    (step : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ, P i → P (i+s)) : ∀ i, P i := by
  classical
  have has : ∃ m : ℕ, 0 < m ∧ Function.Periodic P m := ⟨d,pos,per⟩
  let m := Nat.find has
  have mp : 0 < m ∧ Function.Periodic P m := Nat.find_spec has
  have small : m ≤ 1 := by
    by_contra! ht
    apply prim m ht
    intro S hS s hs
    have sp := cyclic_back pos P per s (step _ hS _ hs)
    by_contra nd
    have nonzero : 0 < s%m :=
      Nat.pos_of_ne_zero (fun eq => nd (Nat.dvd_of_mod_eq_zero eq))
    refine (Nat.mod_lt s mp.1).not_ge (Nat.find_min' has ⟨nonzero,?_⟩)
    intro x
    rw [Int.natCast_emod]
    have a := mp.2.int_mul ((s:ℤ)/m) (x+(s:ℤ)%m)
    rw [Int.cast_id,mul_comm,add_assoc,Int.emod_add_mul_ediv,sp x] at a
    exact a.symm
  have one : Function.Periodic P (1:ℤ) := by
    have : (m:ℤ) = 1 := by omega
    exact this ▸ mp.2
  intro i
  rw [← periodic_mod one i, Int.emod_one]
  exact zero

lemma periodic_range {X : Type} (f : ℤ → X) (n : ℕ) (pos : 0 < n)
    (per : Function.Periodic f n) : (Set.range f).Finite := by
  refine ((Set.finite_Ico (0:ℤ) n).image f).subset ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨z%n,⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩,periodic_mod per z⟩


/- The zero-delay slice is circulant. The backwards switches on
the right propagate equality of rows on this slice to equality at
all delays. The backwards switches on the left ensure that delays
act on the finite set of rows. -/
lemma row_actions {Ss : List (List ℕ)}
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (F : ℤ → ℤ → ℤ → Prop)
    {D : ℕ} (pd : 0 < D) (delay : ∀ i j, Function.Periodic (F i j) D)
    (flat : ∀ i j a, F (i+a) (j+a) 0 ↔ F i j 0)
    (lb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i, ∃ t ∈ S, ∀ j z,
      F (i-t) j z ↔ F i j (z-s))
    (rb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j, ∃ t ∈ S, ∀ i z,
      F i (j-t) z ↔ F i j (z+s)) :
    (∀ i u, F i = F u → ∀ a, F (i+a) = F (u+a)) ∧
    (∀ b i, ∃ v, ∀ j z, F v j z ↔ F i j (z+b)) := by
  have complete (i u) (same : ∀ j, F i j 0 ↔ F u j 0) : F i = F u := by
    let P := fun z => ∀ j, F i j z ↔ F u j z
    have h : Function.Periodic P D := by
      intro z
      exact propext (forall_congr' fun j => by rw [delay i j z,delay u j z])
    have all := primitive_period prim P same pd h (by
      intro S hS s hs z hz j
      obtain ⟨t,_,equ⟩ := rb S hS s hs j
      exact (equ i z).symm.trans ((hz (j-t)).trans (equ u z)))
    exact funext fun j => funext fun z => propext (all z j)
  refine ⟨?_,?_⟩
  · intro i u eq a
    apply complete
    intro j
    have hl := flat i (j-a) a
    have hr := flat u (j-a) a
    rw [sub_add_cancel,eq] at hl
    rw [sub_add_cancel] at hr
    exact hl.trans hr.symm
  · let P := fun b : ℤ => ∀ i, ∃ v, ∀ j z, F v j z ↔ F i j (z-b)
    have h : Function.Periodic P D := by
      intro b
      apply propext
      apply forall_congr'
      intro i
      apply exists_congr
      intro v
      apply forall_congr'
      intro j
      apply forall_congr'
      intro z
      rw [show z-(b+(D:ℤ))=z-b+ -(D:ℤ) by ring,(delay i j).neg (z-b)]
    have all := primitive_period prim P (fun i => ⟨i,by simp⟩) pd h (by
      intro S hS s hs z hz i
      obtain ⟨u,hu⟩ := hz i
      obtain ⟨t,_,equ⟩ := lb S hS s hs u
      exact ⟨u-t,fun j w => by rw [equ,hu,show w-(s:ℤ)-z=w-(z+s) by ring]⟩)
    intro b i
    obtain ⟨v,hv⟩ := all (-b) i
    exact ⟨v,fun j z => by simpa using hv j z⟩


/- A finite graph on these rows realizes the two actions. Both
inclusions for a view are witnessed by switches, with no counting
of distinct terms and no assumptions on repeated lengths. -/
set_option maxHeartbeats 1000000 in
lemma rows_circle {Ss : List (List ℕ)} {k : ℕ}
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (F : ℤ → ℤ → ℤ → Prop)
    {D N : ℕ} (pd : 0 < D) (pn : 0 < N)
    (delay : ∀ i j, Function.Periodic (F i j) D)
    (cyc : Function.Periodic F N)
    (flat : ∀ i j a, F (i+a) (j+a) 0 ↔ F i j 0)
    (lf : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i, ∃ t ∈ S, ∀ j z,
      F (i+s) j z ↔ F i j (z+t))
    (lb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i, ∃ t ∈ S, ∀ j z,
      F (i-t) j z ↔ F i j (z-s))
    (rb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j, ∃ t ∈ S, ∀ i z,
      F i (j-t) z ↔ F i j (z+s))
    (diag : F k k 0) (miss : ¬ F 0 k k)
    (only : ∀ (Y : Type) (_ : Finite Y), Nat.card Y ≤ D →
      ∀ (U V : SetRel Y Y),
        (∀ R : SetRel Y Y, R=U ∨ R=V →
          (∀ x, ∃! y, (x,y) ∈ R) ∧ (∀ x y, ∃ n : ℕ, x ∈ R.preimage^[n] {y})) →
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ U.preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ V.preimage^[n] {y})) →
        ∀ x y, x ∈ U.preimage^[k] {y} → x ∈ V.preimage^[k] {y}) : False := by
  obtain ⟨horiz,slide⟩ := row_actions prim F pd delay flat lb rb
  let X := ↥(Set.range F)
  let : Finite X := (periodic_range F N pn cyc).to_subtype
  let f : ℤ → X := Set.rangeFactorization F
  let sur : Function.Surjective f := Set.rangeFactorization_surjective
  let E : SetRel X X := {p | ∃ i, p.1 = f i ∧ p.2 = f (i+1)}
  let B : SetRel X X := {p | ∀ j z, p.2.val j z ↔ p.1.val j (z+1)}
  have e (n : ℕ) (i : ℤ) (y : X) : f i ∈ E.preimage^[n] {y} ↔ y = f (i+n) := by
    induction n generalizing i with
    | zero =>
      change f i = y ↔ _
      simp [eq_comm]
    | succ n ih =>
      rw [unroll_one]
      constructor
      · rintro ⟨_,⟨u,eq,rfl⟩,h⟩
        have := horiz _ _ (congrArg Subtype.val (show f i = f u from eq)) (n+1)
        rw [(ih _).mp h]
        apply Subtype.ext
        change F (u+1+n) = F (i+n.succ)
        rw [Nat.cast_succ,show u+1+n = u+(n+1) by ring]
        exact this.symm
      · intro eq
        exact ⟨f (i+1),⟨i,rfl,rfl⟩,(ih _).mpr (by
          rw [eq,Nat.cast_succ,show i+1+n = i+(n+1) by ring])⟩
  have b (n : ℕ) (x y : X) :
      x ∈ B.preimage^[n] {y} ↔ ∀ j z, y.val j z ↔ x.val j (z+n) := by
    induction n generalizing x with
    | zero =>
      change x = y ↔ _
      constructor
      · rintro rfl
        simp
      · intro h
        exact Subtype.ext (funext fun j => funext fun z => propext (by simpa using (h j z).symm))
    | succ n ih =>
      rw [unroll_one]
      constructor
      · rintro ⟨u,hu,h⟩ j z
        rw [(ih u).mp h j z,hu j (z+n),Nat.cast_succ,add_assoc]
      · intro h
        obtain ⟨i,rfl⟩ := sur x
        obtain ⟨v,hv⟩ := slide 1 i
        refine ⟨f v,hv,(ih _).mpr ?_⟩
        intro j z
        rw [h,Nat.cast_succ,← add_assoc]
        exact (hv j (z+n)).symm
  have transB (x y : X) : ∃ n : ℕ, x ∈ B.preimage^[n] {y} := by
    obtain ⟨i,rfl⟩ := sur x
    obtain ⟨u,rfl⟩ := sur y
    let P := fun a : ℤ => ∃ n : ℕ, ∀ j z, F (i+a) j z ↔ F i j (z+n)
    have all := primitive_period prim P ⟨0,by simp⟩ pn (by
      intro a
      unfold P
      rw [← add_assoc,cyc]) (by
      rintro S hS s hs v ⟨n,h⟩
      obtain ⟨t,ht,rule⟩ := lf S hS s hs (i+v)
      refine ⟨t+n,fun j z => ?_⟩
      rw [← add_assoc,rule,h,Nat.cast_add,add_assoc])
    obtain ⟨n,h⟩ := all (u-i)
    rw [show i+(u-i)=u by ring] at h
    exact ⟨n,(b _ _ _).mpr h⟩
  have size : Nat.card X ≤ D := by
    choose g hg using fun i : Fin D => slide i.val 0
    let h := fun i : Fin D => f (g i)
    rw [← Nat.card_fin D]
    apply Nat.card_le_card_of_surjective h
    intro y
    obtain ⟨n,w⟩ := transB (f 0) y
    let i : Fin D := ⟨n%D,Nat.mod_lt _ pd⟩
    refine ⟨i,Subtype.ext (funext fun j => funext fun z => propext ?_)⟩
    have he : F 0 j (z+(i.val:ℤ)) = F 0 j (z+n) := by
      have p := (delay 0 j).nat_mul (n/D) (z+i.val)
      rw [← Nat.cast_mul,add_assoc,← Nat.cast_add,
        show i.val+n/D*D=n by rw [mul_comm (n/D),Nat.mod_add_div]] at p
      exact p.symm
    exact (hg i j z).trans ((iff_of_eq he).trans ((b _ _ _).mp w j z).symm)
  have neg : f 0 ∉ B.preimage^[k] {f k} := by
    intro h
    apply miss
    simpa only [zero_add] using! ((b _ _ _).mp h (k:ℤ) 0).mp diag
  refine neg (only X inferInstance size E B ?_ ?_ (f 0) (f k) ?_)
  · rintro R (rfl|rfl)
    · constructor
      · intro x
        obtain ⟨i,rfl⟩ := sur x
        have he (y) : (f i,y) ∈ E ↔ y=f (i+1) := by
          simpa only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,
            exists_eq_left,Nat.cast_one] using e 1 i y
        exact ⟨_,(he _).mpr rfl,fun y => (he y).mp⟩
      · intro x y
        obtain ⟨i,rfl⟩ := sur x
        obtain ⟨u,rfl⟩ := sur y
        let n := ((u-i)%N).toNat
        refine ⟨n,(e n _ _).mpr (Subtype.ext ?_)⟩
        change F u=F (i+n)
        have a := periodic_mod (show Function.Periodic (fun z => F (i+z)) N from
          fun z => by dsimp; rw [← add_assoc,cyc]) (u-i)
        rw [show (n:ℤ)=(u-i)%N from Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        simpa using a.symm
    · refine ⟨?_,transB⟩
      intro x
      obtain ⟨i,rfl⟩ := sur x
      obtain ⟨v,hv⟩ := slide 1 i
      refine ⟨f v,hv,?_⟩
      intro y hy
      exact Subtype.ext (funext fun j => funext fun z => propext ((hy j z).trans (hv j z).symm))
  · intro S hS x y
    obtain ⟨i,rfl⟩ := sur x
    constructor
    · rintro ⟨s,hs,p⟩
      rw [(e _ _ _).mp p]
      obtain ⟨t,ht,rule⟩ := lf S hS s hs i
      exact ⟨t,ht,(b _ _ _).mpr rule⟩
    · rintro ⟨s,hs,p⟩
      obtain ⟨u,rfl⟩ := sur y
      obtain ⟨t,ht,rule⟩ := lb S hS s hs u
      have equ : F (u-t) = F i := by
        funext j z
        apply propext
        exact (rule _ _).trans (by simpa using! (b _ _ _).mp p j (z-s))
      refine ⟨t,ht,(e _ _ _).mpr (Subtype.ext ?_)⟩
      simpa only [sub_add_cancel] using! horiz _ _ equ t
  · exact (e _ _ _).mpr (by simp)


lemma plateau {X : Type} [Fintype X] (P : ℕ → X → Prop) (m : ℕ)
    (cap : Fintype.card X ≤ m)
    (step : ∀ i, i ≤ m → ∀ x, P i x → P (i+1) x) :
    ∃ i, i ≤ m ∧ ∀ x, P (i+1) x → P i x := by
  classical
  let A := fun i => Finset.univ.filter (P i)
  by_contra! miss
  have inc (i) (hi : i ≤ m) : A i ⊂ A (i+1) := by
    refine ⟨fun x h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, step i hi x
      (Finset.mem_filter.mp h).2⟩,?_⟩
    obtain ⟨x,h,hn⟩ := miss i hi
    exact fun sub => hn (Finset.mem_filter.mp
      (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩))).2
  have lb (i) (hi : i ≤ m+1) : i ≤ (A i).card := by
    induction i with
    | zero => omega
    | succ n ih =>
      have := Finset.card_lt_card (inc n (by omega))
      exact le_trans (Nat.succ_le_succ (ih (by omega))) this
  exact (Nat.not_succ_le_self m) ((lb _ le_rfl).trans ((Finset.card_le_univ _).trans cap))


/- Short paths between phases. The property recorded for a shift
has a margin which is spent once per transition. -/
lemma short_routes {Ss : List (List ℕ)}
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    {c : ℕ} (pc : 0 < c) {m B : ℤ} (pm : 0 ≤ m)
    (A : ℤ → ℤ → ℤ → Prop) (cyc : Function.Periodic A c)
    (step : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ, ∃ u : ℤ, |u| ≤ m ∧
      ∀ j z, |z|+m ≤ B → A (i+s) j z → A i j (z+u))
    (a b : ℤ) :
    ∃ u : ℤ, |u| ≤ c*m ∧ ∀ j z, |z|+c*m ≤ B → A b j z → A a j (z+u) := by
  let P := fun (n : ℕ) i => ∃ u : ℤ, |u| ≤ n*m ∧
    ∀ j z, |z|+n*m ≤ B → A i j z → A a j (z+u)
  have le (n q) (hn : n ≤ q) (i) (h : P n i) : P q i := by
    obtain ⟨u,hu,hw⟩ := h
    have ge := mul_le_mul_of_nonneg_right (show (n:ℤ) ≤ q by omega) pm
    exact ⟨u,hu.trans ge,fun j z hz => hw j z (by omega)⟩
  have per (n) : Function.Periodic (P n) c := by
    intro i
    unfold P
    rw [cyc i]
  obtain ⟨n,hn,fix⟩ := plateau (fun n (i : Fin c) => P n i.val)
    c (by simp) (fun n _ i => le _ _ (by omega) _)
  have stop (i : ℤ) (h : P (n+1) i) : P n i := by
    let u : Fin c := ⟨(i%c).toNat,by
      have := Int.emod_lt_of_pos i (show 0 < (c:ℤ) by omega)
      omega⟩
    have eq : (u.val:ℤ) = i%c := Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))
    have atU : P (n+1) u.val := by rwa [eq,periodic_mod (per _) i]
    have := fix u atU
    change P n u.val at this
    rwa [eq,periodic_mod (per _) i] at this
  have all : ∀ i : ℤ, P n (a+i) := by
    refine primitive_period prim (fun i => P n (a+i)) ?zero pc ?per ?step
    case per =>
      intro i
      change P n (a+(i+c)) = P n (a+i)
      rw [← add_assoc,per n (a+i)]
    case step =>
      intro S hS s hs i h
      obtain ⟨u,hu,hw⟩ := h
      obtain ⟨v,hv,move⟩ := step S hS s hs (a+i)
      apply stop
      refine ⟨v+u,?_,?_⟩
      · rw [Nat.cast_succ, add_mul,one_mul]
        have := abs_add_le v u
        omega
      intro j z hz hz'
      rw [Nat.cast_succ,add_mul,one_mul] at hz
      have := abs_add_le z v
      have := mul_nonneg (show (0:ℤ) ≤ n by omega) pm
      rw [← add_assoc] at hz'
      rw [← add_assoc]
      exact hw j _ (by omega) (move j _ (by omega) hz')
    case zero =>
      refine ⟨0,?_,?_⟩
      · simpa only [abs_zero] using mul_nonneg (show (0:ℤ) ≤ n by omega) pm
      · simp
  have := all (b-a)
  rw [show a+(b-a)=b by ring] at this
  exact le _ _ hn _ this


/- A periodic cut must be crossed by a minimum and by a maximum
length. The two facts come from the two choices of monotone delay
in the chain construction. -/
lemma extreme_cut {Ss : List (List ℕ)} {k c : ℕ} (pc : 0 < c)
    (hp : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s) (hd : Determines Ss k)
    (q : ℤ → Prop) (cyc : Function.Periodic q c) (low : ¬ q 0) (high : q k)
    (early : Bool) :
    ∃ S ∈ Ss, ∃ s ∈ S, (∀ t ∈ S, if early then s ≤ t else t ≤ s) ∧
      ∃ i : ℤ, q (i+s) ∧ ¬ q i := by
  classical
  by_contra miss
  let f := fun i : ℕ => decide (q i)
  let p := fun i n : ℕ => if early then n ≤ i else i ≤ n
  refine heights_negative hp (chain_heights (k := k) f p ?_ ?_ ?_ ?_) hd
  · simp [f,low,high]
  · cases early <;> exact le_rfl
  · intro i n _ h
    cases early <;> exact Nat.succ_le_succ h
  · intro S hS i s _ hs diff
    have ne : ¬ ∀ t ∈ S, if early then s ≤ t else t ≤ s := by
      intro ge
      have move (x : ℤ) (hx : ¬ q x) : ¬ q (x+s) :=
        fun t => miss ⟨S,hS,s,hs,ge,x,t,hx⟩
      have per := cyclic_back pc (fun x => ¬ q x)
        (fun x => congrArg Not (cyc x)) s move
      have iff : q ((i:ℤ)+s) ↔ q i := not_iff_not.mp (iff_of_eq (per i))
      exact diff (by simp [f,iff])
    push Not at ne
    obtain ⟨t,ht,ht'⟩ := ne
    refine ⟨t,ht,?_⟩
    intro n hn
    cases early <;> simp only [p,if_true,Bool.false_eq_true,if_false] at hn ht' ⊢ <;> omega


/- A necessary test uses only the gcd of minima and the gcd of maxima. -/
lemma extreme_dvd {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s) (h : Determines Ss k) :
    ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k := by
  intro early a pa ha
  by_contra nd
  have ne : ¬ (a:ℤ) ∣ k := by exact_mod_cast nd
  have per : Function.Periodic (fun x : ℤ => ¬ (a:ℤ) ∣ x) a := by
    intro i
    simp
  obtain ⟨S,hS,s,hs,e,i,u,v⟩ := extreme_cut pa hp h _ per (by simp) ne early
  exact u (dvd_add (not_not.mp v) (by exact_mod_cast ha S hS s hs e))

lemma least_cycle {X : Type} (f : ℤ → X) {c : ℕ} (pc : 0 < c)
    (cyc : Function.Periodic f c) :
    ∃ d : ℕ, 0 < d ∧ d ≤ c ∧ Function.Periodic f d ∧
      ∀ s : ℕ, Function.Periodic f s → d ∣ s := by
  classical
  have has : ∃ n : ℕ, 0 < n ∧ Function.Periodic f n := ⟨c,pc,cyc⟩
  let d := Nat.find has
  have ed : 0 < d ∧ Function.Periodic f d := Nat.find_spec has
  refine ⟨d,ed.1,Nat.find_min' has ⟨pc,cyc⟩,ed.2,?_⟩
  intro s sp
  by_contra nd
  have nonzero : 0 < s%d := Nat.pos_of_ne_zero (fun eq => nd (Nat.dvd_of_mod_eq_zero eq))
  refine (Nat.mod_lt s ed.1).not_ge (Nat.find_min' has ⟨nonzero,?_⟩)
  intro x
  rw [Int.natCast_emod]
  have a := ed.2.int_mul ((s:ℤ)/d) (x+(s:ℤ)%d)
  rw [Int.cast_id,mul_comm,add_assoc,Int.emod_add_mul_ediv,sp x] at a
  exact a.symm

lemma cut_of_dvd {Ss : List (List ℕ)} {k c : ℕ} (pc : 0 < c)
    (_hp : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k)
    (q : ℤ → Prop) (cyc : Function.Periodic q c) (low : ¬ q 0) (high : q k)
    (early : Bool) :
    ∃ S ∈ Ss, ∃ s ∈ S, (∀ t ∈ S, if early then s ≤ t else t ≤ s) ∧
      ∃ i : ℤ, q (i+s) ∧ ¬ q i := by
  by_contra miss
  obtain ⟨d,pd,_,per,least⟩ := least_cycle q pc cyc
  have dk : d ∣ k := by
    apply hd early d pd
    intro S hS s hs ge
    apply least
    have move (x : ℤ) (hx : ¬ q x) : ¬ q (x+s) :=
      fun t => miss ⟨S,hS,s,hs,ge,x,t,hx⟩
    have e := cyclic_back pc (fun x => ¬ q x) (fun x => congrArg Not (cyc x)) s move
    exact fun i => propext (not_iff_not.mp (iff_of_eq (e i)))
  obtain ⟨n,rfl⟩ := dk
  rw [Nat.cast_mul,mul_comm] at high
  exact low ((show q ((n:ℤ)*d) ↔ q 0 by simpa using iff_of_eq (per.nat_mul n 0)).mp high)


/- Opposite shifts determine a period in the whole working interval.
On one interval of width u-v they implement a rotation. The two
implications then propagate the resulting equivalence outwards. -/
lemma local_period (P : ℤ → Prop) {u v T : ℤ}
    (pu : 0 < u) (nv : v < 0) (room : u-v ≤ T)
    (up : ∀ z, |z| ≤ T → P z → P (z+u))
    (down : ∀ z, |z| ≤ T → P z → P (z+v)) :
    ∃ Q : ℤ → Prop, Function.Periodic Q (u-v) ∧ ∀ z, |z| ≤ T → (P z ↔ Q z) := by
  let d := u-v
  have dd : d = u-v := rfl
  have pd : 0 < d := by unfold d; omega
  let Q := fun z : ℤ => P (z%d)
  have per : Function.Periodic Q d := fun z => by simp [Q]
  have flip : Function.Periodic Q u := by
    have h : Function.Periodic Q (d.toNat:ℤ) := by rwa [Int.toNat_of_nonneg pd.le]
    apply cyclic_back (by omega : 0 < d.toNat) Q h u
    intro z hz
    have a := Int.emod_nonneg z pd.ne'
    have b := Int.emod_lt_of_pos z pd
    have w : |z%d| ≤ T := abs_le.mpr (by change d ≤ T at room; omega)
    have hv : P (z%d) := hz
    rw [show Q (z+u) = Q (z%d+u) from
        (periodic_mod (f := fun x => Q (x+u))
          (show Function.Periodic (fun x => Q (x+u)) d from fun x => by
            dsimp only; rw [add_right_comm,per]) z).symm]
    by_cases lt : z%d+u < d
    · unfold Q
      rw [Int.emod_eq_of_lt (by omega) lt]
      exact up _ w hv
    · rw [show z%d+u=z%d+v+d by unfold d; ring,per]
      unfold Q
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact down _ w hv
  have lower : Function.Periodic Q v := by
    intro z
    rw [← per (z+v),show z+v+d=z+u by unfold d; ring,flip]
  refine ⟨Q,per,?_⟩
  let dist := fun z : ℤ => (-z).toNat + (z-d+1).toNat
  have core (z) (tz : |z| ≤ T) (n : ℕ) (hn : dist z ≤ n) : P z ↔ Q z := by
    induction n using Nat.strong_induction_on generalizing z with
    | h n ih =>
      rw [abs_le] at tz
      unfold dist at hn
      change d ≤ T at room
      by_cases neg : z < 0
      · have a := ih (dist (z+u)) (by unfold dist; omega)
          (z+u) (abs_le.mpr (by omega)) le_rfl
        have b := ih (dist (z-v)) (by unfold dist; omega)
          (z-v) (abs_le.mpr (by omega)) le_rfl
        rw [flip] at a
        rw [← lower (z-v),sub_add_cancel] at b
        refine ⟨fun h => a.mp (up z (abs_le.mpr tz) h),fun h => ?_⟩
        simpa only [sub_add_cancel] using down (z-v)
          (abs_le.mpr (by omega)) (b.mpr h)
      by_cases small : z < d
      · simp only [Q,Int.emod_eq_of_lt (by omega : 0 ≤ z) small]
      have a := ih (dist (z+v)) (by unfold dist; omega)
        (z+v) (abs_le.mpr (by omega)) le_rfl
      have b := ih (dist (z-u)) (by unfold dist; omega)
        (z-u) (abs_le.mpr (by omega)) le_rfl
      rw [lower] at a
      rw [← flip (z-u),sub_add_cancel] at b
      refine ⟨fun h => a.mp (down z (abs_le.mpr tz) h),fun h => ?_⟩
      simpa only [sub_add_cancel] using up (z-u)
        (abs_le.mpr (by omega)) (b.mpr h)
  exact fun z tz => core z tz _ le_rfl


lemma translated_period {X : Type} {f : ℤ → X} {d : ℤ}
    (per : Function.Periodic f d) (a : ℤ) :
    Function.Periodic (fun i => f (i+a)) d := by
  intro i
  dsimp only
  rw [add_right_comm,per]

lemma small_move {P Q : ℤ → Prop} {d : ℕ} (pd : 0 < d)
    (p : Function.Periodic P d) (q : Function.Periodic Q d)
    (u : ℤ) (h : ∀ z : ℤ, |z| ≤ d → P z → Q (z+u)) : ∀ z, P z → Q (z+u) := by
  intro z
  have a := Int.emod_nonneg z (show (d:ℤ) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos z (show (d:ℤ) > 0 by omega)
  have c := h (z%d) (abs_le.mpr (by omega))
  rw [periodic_mod p z] at c
  exact fun t => (periodic_mod (translated_period q u) z).mp (c t)

/- Transport a local periodic extension Q of P to R along two
oppositely directed shifts. The round trip is a period of Q. -/
lemma reflect_period {P Q R : ℤ → Prop} {d : ℕ} (pd : 0 < d)
    {T M u v : ℤ} (room : d + 2*M ≤ T)
    (p : Function.Periodic Q d) (valid : ∀ z, |z| ≤ T → (P z ↔ Q z))
    (hu : |u| ≤ M) (hv : |v| ≤ M)
    (out : ∀ z, |z|+M ≤ T → R z → P (z+u))
    (inc : ∀ z, |z|+M ≤ T → P z → R (z+v)) :
    ∃ W : ℤ → Prop, Function.Periodic W d ∧ ∀ z, |z|+2*M ≤ T → (R z ↔ W z) := by
  have pos := abs_nonneg u
  have cyc : Function.Periodic Q (v+u) := by
    apply cyclic_back pd Q p
    apply small_move pd p p
    intro z hz h
    have := abs_add_le z v
    have := abs_add_le (z+v) u
    rw [← add_assoc]
    exact (valid _ (by omega)).mp (out _ (by omega)
      (inc _ (by omega) ((valid _ (by omega)).mpr h)))
  refine ⟨_,translated_period p u,?_⟩
  intro z hz
  constructor
  · have := abs_add_le z u
    exact fun h => (valid _ (by omega)).mp (out _ (by omega) h)
  · intro h
    have sub : |z-v| ≤ |z|+|v| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le z (-v)
    have ha := cyc (z-v)
    rw [show z-v+(v+u)=z+u by ring] at ha
    simpa only [sub_add_cancel] using inc (z-v) (by omega)
      ((valid _ (by omega)).mpr (ha.mp h))


set_option maxHeartbeats 1300000 in
lemma periodic_table {X : Type} (P : X → ℤ → Prop)
    (o : X) {B C u v : ℤ} (pc : 0 < C) (room : 10*C ≤ B)
    (hu : 0 < u) (hu' : u ≤ C) (hv : v < 0) (hv' : -C ≤ v)
    (up : ∀ z, |z|+C ≤ B → P o z → P o (z+u))
    (dn : ∀ z, |z|+C ≤ B → P o z → P o (z+v))
    (path : ∀ x y, ∃ a : ℤ, |a| ≤ 2*C ∧
      ∀ z, |z|+2*C ≤ B → P x z → P y (z+a)) :
    ∃ d : ℕ, 0 < d ∧ (d:ℤ) ≤ 2*C ∧
      ∃ V : X → ℤ → Prop, (∀ x, Function.Periodic (V x) d) ∧
        (∀ x z, |z|+5*C ≤ B → (P x z ↔ V x z)) ∧
        ∀ x y a, |a| ≤ 2*C → (∀ z, |z|+2*C ≤ B → P x z → P y (z+a)) →
          ∀ z, V x z ↔ V y (z+a) := by
  let d := (u-v).toNat
  have hd : (d:ℤ) = u-v := Int.toNat_of_nonneg (by omega)
  have pd : 0 < d := by omega
  obtain ⟨Q,per,ok⟩ := local_period (P o) hu hv (show u-v ≤ B-C by omega)
    (fun z hz => up z (by omega)) (fun z hz => dn z (by omega))
  rw [← hd] at per
  have all (x : X) : ∃ W : ℤ → Prop, Function.Periodic W d ∧
      ∀ z, |z|+5*C ≤ B → (P x z ↔ W z) := by
    obtain ⟨a,ha,ax⟩ := path x o
    obtain ⟨b,hb,bx⟩ := path o x
    obtain ⟨W,hp,hw⟩ := reflect_period (R := P x) pd (by omega : (d:ℤ)+2*(2*C) ≤ B-C)
      per ok ha hb (fun z h => ax z (by omega)) (fun z h => bx z (by omega))
    exact ⟨W,hp,fun z h => hw _ (by omega)⟩
  choose V period valid using all
  have shift (x y) (a : ℤ) (ha : |a| ≤ 2*C)
      (mv : ∀ z, |z|+2*C ≤ B → P x z → P y (z+a)) : ∀ z, V x z → V y (z+a) := by
    apply small_move pd (period x) (period y)
    intro z hz hv
    have := abs_add_le z a
    exact (valid _ _ (by omega)).mp (mv _ (by omega) ((valid _ _ (by omega)).mpr hv))
  refine ⟨d,pd,by omega,V,period,valid,?_⟩
  intro x y a ha mv z
  obtain ⟨b,hb,back⟩ := path y x
  have go := shift _ _ _ ha mv
  have ret := shift _ _ _ hb back
  have loop := cyclic_back pd _ (period x) (a+b) (fun w h =>
    by rw [← add_assoc]; exact ret _ (go _ h))
  refine ⟨go z,fun h => ?_⟩
  rw [← loop z, ← add_assoc]
  exact ret _ h


/- At most c moves suffice in a periodic implication on c
positions. The implication may depend on the step number. -/
lemma phase_reach {c : ℕ} (pc : 0 < c) (a b : ℤ)
    (S : ℕ → Prop)
    (access : ∀ q : ℤ → Prop, Function.Periodic q c → q a →
      (∀ s : ℕ, S s → ∀ i, q i → q (i+s)) → q b)
    (P : ℕ → ℤ → Prop) (base : P 0 a)
    (cyc : ∀ n, Function.Periodic (P n) c)
    (inc : ∀ n, n < c → ∀ i, P n i → P (n+1) i)
    (step : ∀ n, n < c → ∀ s : ℕ, S s → ∀ i, P n i → P (n+1) (i-s)) : P c b := by
  have extend (n j) (le : n ≤ j) (hj : j ≤ c) (x) (h : P n x) : P j x := by
    induction j,le using Nat.le_induction with
    | base => exact h
    | succ j _ ih => exact inc j hj x (ih (by omega))
  classical
  let U := fun n => Finset.univ.filter fun i : Fin c => P n i.val
  have lower (n) (hn : n ≤ c) : P c b ∨ n+1 ≤ (U n).card := by
    induction n with
    | zero =>
      right
      let t : Fin c := ⟨(a%c).toNat,by
        have := Int.emod_lt_of_pos a (show 0 < (c:ℤ) by omega)
        omega⟩
      have eq : (t.val:ℤ) = a%c := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
      exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rwa [eq,periodic_mod (cyc _)]⟩⟩
    | succ n ih =>
      rcases ih (by omega) with h|h
      · exact Or.inl h
      by_cases stable : ∀ i, P (n+1) i → P n i
      · left
        refine extend n c (by omega) le_rfl b
          (access (P n) (cyc n) (extend 0 n (by omega) (by omega) a base) ?_)
        intro s hs i hi
        have f : Function.Periodic (P n) (-(s:ℤ)) := cyclic_back pc _ (cyc n) _ (by
          intro j hj
          rw [← sub_eq_add_neg]
          exact stable _ (step n hn s hs j hj))
        simpa using (f.neg i).mpr hi
      right
      have more : U n ⊂ U (n+1) := by
        refine ⟨fun x h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc n hn _
          (Finset.mem_filter.mp h).2⟩,?_⟩
        intro sub
        apply stable
        intro i hi
        let t : Fin c := ⟨(i%c).toNat,by
          have := Int.emod_lt_of_pos i (show 0 < (c:ℤ) by omega)
          omega⟩
        have eq : (t.val:ℤ) = i%c := Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))
        have ht : t ∈ U (n+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          rwa [eq,periodic_mod (cyc _)]⟩
        have h' : P n t.val := (Finset.mem_filter.mp (sub ht)).2
        rwa [eq,periodic_mod (cyc _)] at h'
      exact (Nat.succ_le_succ h).trans (Finset.card_lt_card more)
  rcases lower c le_rfl with h | h
  · exact h
  exfalso
  have he : (U c).card ≤ c := by simpa using (Finset.card_le_univ (U c))
  omega


lemma timed_route {Ss : List (List ℕ)} {c : ℕ} (pc : 0 < c) {m : ℤ} (pm : 0 < m)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (A : ℕ → ℤ → ℤ → Prop)
    (cyc : ∀ n, Function.Periodic (A n) c)
    (inc : ∀ n, n<c → ∀ i z, A n i z → A (n+1) i z)
    (mv : ∀ n, n<c → ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ,
      ∃ t ∈ S, ∀ z, A n (i+s) z → A (n+1) i (z+((t:ℤ)-s)))
    (a b : ℤ) (J : ℤ → Prop) (hz : J 0) (add : ∀ u v, J u → J v → J (u+v))
    (access : ∀ q : ℤ → Prop, Function.Periodic q c → q a →
      (∀ S ∈ Ss, ∀ s ∈ S, (∀ t ∈ S, J ((t:ℤ)-s)) → ∀ i, q i → q (i+s)) → q b) :
    ∃ u : ℤ, |u| ≤ c*m ∧ J u ∧ ∀ z, A 0 a z → A c b (z+u) := by
  let P := fun (n : ℕ) (i : ℤ) => ∃ u : ℤ, |u| ≤ n*m ∧ J u ∧
    ∀ z, A 0 a z → A n i (z+u)
  let S := fun s : ℕ => ∃ T ∈ Ss, s ∈ T ∧ ∀ t ∈ T, J ((t:ℤ)-s)
  refine phase_reach pc a b S (fun q per start step => access q per start
    (fun T hT s hs good => step s ⟨T,hT,hs,good⟩)) P ⟨0,by simp,hz,by simp⟩ ?_ ?_ ?_
  · intro n i
    unfold P
    rw [cyc n i]
  · rintro n hn i ⟨u,hu,ju,go⟩
    refine ⟨u,?_,ju,fun z h => inc n hn i _ (go _ h)⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    omega
  · rintro n hn s ⟨T,hT,hs,good⟩ i ⟨u,hu,ju,go⟩
    obtain ⟨t,ht,move⟩ := mv n hn T hT s hs (i-s)
    rw [sub_add_cancel] at move
    refine ⟨u+((t:ℤ)-s),?_,add _ _ ju (good t ht),?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
      have hs' := bounds _ hT _ hs
      have ht' := bounds _ hT _ ht
      exact (abs_add_le _ _).trans (add_le_add hu (abs_le.mpr (by omega)))
    · intro z h
      rw [← add_assoc]
      exact move _ (go z h)

lemma prim_access {Ss : List (List ℕ)} {c : ℕ} (pc : 0 < c)
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (a b : ℤ) (q : ℤ → Prop) (cyc : Function.Periodic q c) (start : q a)
    (step : ∀ S ∈ Ss, ∀ s ∈ S, (∀ _t ∈ S, True) → ∀ i, q i → q (i+s)) : q b := by
  have all := primitive_period prim (fun i => q (a+i)) (by simpa) pc
    (by intro i; dsimp; rw [← add_assoc,cyc])
    (by intro S hS s hs i h; rw [← add_assoc]; exact step S hS s hs (by simp) _ h)
  simpa using all (b-a)

lemma phase_diff {c i j a b : ℤ} (ha : c ∣ a-i) (hb : c ∣ b-j) :
    c ∣ b-a-(j-i) := by
  rw [show b-a-(j-i)=b-j-(a-i) by ring]
  exact dvd_sub hb ha

lemma phase_same {c i a b : ℤ} (ha : c ∣ a-i) (hb : c ∣ b-i) : c ∣ b-a := by
  rw [show b-a=b-i-(a-i) by ring]
  exact dvd_sub hb ha


/- A column at arbitrary delay has an equal column on the zero
slice, near any prescribed row. First move the delay by a multiple
of its period. Bring it to zero modulo c using at most c reverse
switches and finally translate by the remaining multiple of c. -/
set_option maxHeartbeats 1200000 in
lemma nearby_column {Ss : List (List ℕ)} {c d : ℕ} (pc : 0 < c) (pd : 0 < d)
    {m : ℤ} (pm : 0 < m)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (F : ℤ → ℤ → ℤ → Prop)
    (delay : ∀ i j, Function.Periodic (F i j) d)
    (sync : ∀ i j z, F i (j+c) (z+c) = F i j z)
    (rb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j, ∃ t ∈ S, ∀ i z,
      F i (j-t) z ↔ F i j (z+s))
    (a j z : ℤ) :
    ∃ l, |a-l| ≤ d+c*m ∧ ∀ i, F i j z = F i l 0 := by
  let w := j-a + (z-(j-a))%d
  let P := fun (n : ℕ) (r : ℤ) => ∃ l h : ℤ, (c:ℤ) ∣ h-r ∧
    |a-l+h| ≤ d+n*m ∧ ∀ i, F i j z=F i l h
  have per (n) : Function.Periodic (P n) c := by
    intro r
    unfold P
    simp only [← sub_sub,dvd_sub_left (dvd_refl (c:ℤ))]
  have start : P 0 w := by
    refine ⟨j,w,by simp,?_,?_⟩
    · have := Int.emod_nonneg (z-(j-a)) (by omega : (d:ℤ)≠0)
      have := Int.emod_lt_of_pos (z-(j-a)) (by omega : 0<(d:ℤ))
      unfold w
      rw [Nat.cast_zero,zero_mul]
      exact abs_le.mpr (by omega)
    · intro i
      have pp : Function.Periodic (fun u => F i j (j-a+u)) d := by
        intro u
        dsimp
        rw [← add_assoc,delay]
      simpa [w] using (periodic_mod pp (z-(j-a))).symm
  let S := fun s => ∃ T ∈ Ss, s ∈ T
  have done : P c 0 := by
    refine phase_reach pc w 0 S (fun q cyc h step =>
      prim_access pc prim _ _ q cyc h (fun T hT s hs _ => step _ ⟨T,hT,hs⟩)) P start per ?_ ?_
    · rintro n _ r ⟨l,h,hr,e,eq⟩
      refine ⟨l,h,hr,?_,eq⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      omega
    · rintro n _ s ⟨T,hT,hs⟩ r ⟨l,h,hr,e,eq⟩
      obtain ⟨t,ht,move⟩ := rb T hT s hs l
      refine ⟨l-t,h-s,?_,?_,?_⟩
      · rwa [show h-s-(r-s)=h-r by ring]
      · have hs' := bounds _ hT _ hs
        have ht' := bounds _ hT _ ht
        rw [Nat.cast_succ,add_mul,one_mul]
        rw [abs_le] at e ⊢
        omega
      · intro i
        rw [eq,propext (move i _),sub_add_cancel]
  obtain ⟨l,h,div,le,eq⟩ := done
  rw [sub_zero] at div
  obtain ⟨u,hu⟩ := div
  refine ⟨l-h,by rwa [show a-(l-h)=a-l+h by ring],?_⟩
  intro i
  have pp : Function.Periodic (fun v => F i (l-h+v) v) c := by
    intro v
    dsimp
    rw [← add_assoc,sync]
  have hh := pp.int_mul u 0
  rw [Int.cast_id, mul_comm, ← hu,zero_add,sub_add_cancel,add_zero] at hh
  exact (eq i).trans hh


/- Only the bounded part of the circulant slice is needed. All
rows are translates in the delay coordinate of a single row. A
nearby repetition therefore exists, and the nearby-column lemma
turns it into a global period in the first coordinate. -/
set_option maxHeartbeats 1500000 in
lemma window_flat {Ss : List (List ℕ)} {c d : ℕ} (pc : 0 < c) (pd : 0 < d)
    {m : ℤ} (pm : 0 < m) (bd : (d:ℤ) ≤ 2*(c*m))
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (F : ℤ → ℤ → ℤ → Prop)
    (delay : ∀ i j, Function.Periodic (F i j) d)
    (cyc : Function.Periodic F ((d*c:ℕ):ℤ))
    (sync : ∀ i j z, F i (j+c) (z+c) = F i j z)
    (lf : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i, ∃ t ∈ S, ∀ j z,
      F (i+s) j z ↔ F i j (z+t))
    (rb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j, ∃ t ∈ S, ∀ i z,
      F i (j-t) z ↔ F i j (z+s))
    (near : ∀ i j a, |i-j| ≤ 5*(c*m) → (F (i+a) (j+a) 0 ↔ F i j 0)) :
    ∀ i j a, F (i+a) (j+a) 0 ↔ F i j 0 := by
  let row := fun v j z : ℤ => F 0 j (z+v)
  have pv : Function.Periodic row d := by
    intro i
    funext j z
    unfold row
    rw [← add_assoc,delay]
  let P := fun i => ∃ v, F i=row v
  have all := primitive_period prim P ⟨0,by funext j z; simp [row]⟩ (Nat.mul_pos pd pc)
    (by intro i; unfold P; rw [cyc]) (by
      rintro S hS s hs i ⟨v,hv⟩
      obtain ⟨t,_,mv⟩ := lf S hS s hs i
      refine ⟨t+v,?_⟩
      funext j z
      rw [propext (mv j z),hv]
      simp only [row,add_assoc])
  have reps (i : Fin (d+1)) : ∃ v : Fin d, F i.val=row v.val := by
    obtain ⟨v,h⟩ := all i.val
    refine ⟨⟨(v%d).toNat,by have := Int.emod_lt_of_pos v (show (0:ℤ)<d by omega); omega⟩,?_⟩
    rw [show (((v%d).toNat : ℕ):ℤ) = v%d from Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by omega)),periodic_mod pv]
    exact h
  choose g hg using reps
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have rep : ∃ i u : ℤ, i<u ∧ u-i≤d ∧ F i=F u := by
    have e : F x.val=F y.val := by rw [hg,hg y,eq]
    by_cases h : x.val<y.val
    · exact ⟨x.val,y.val,by omega,by omega,e⟩
    exact ⟨y.val,x.val,by omega,by omega,e.symm⟩
  obtain ⟨i,u,lt,le,e⟩ := rep
  have per : Function.Periodic F (u-i) := by
    intro r
    funext j z
    obtain ⟨l,hl,q⟩ := nearby_column pc pd pm bounds prim F delay sync rb r j z
    rw [q,q r]
    have left := near i (l-(r-i)) (r-i) (abs_le.mpr (by rw [abs_le] at hl; omega))
    have right := near u (l-(r-i)) (r-i) (abs_le.mpr (by rw [abs_le] at hl; omega))
    rw [sub_add_cancel,show i+(r-i)=r by ring,e] at left
    rw [sub_add_cancel,show u+(r-i)=r+(u-i) by ring] at right
    exact propext (right.trans left.symm)
  intro a b t
  let l := b+(a-b)%(u-i)
  have small : |l-b| ≤ 5*(c*m) := by
    have hn := Int.emod_nonneg (a-b) (show u-i≠0 by omega)
    have hp := Int.emod_lt_of_pos (a-b) (show 0<u-i by omega)
    unfold l
    rw [abs_le]
    omega
  have reduce (j : ℤ) : F (l+j)=F (a+j) := by
    have eq := per.int_mul ((a-b)/(u-i)) (l+j)
    rw [Int.cast_id,mul_comm,show l+j+(u-i)*((a-b)/(u-i)) =
      b+((a-b)%(u-i)+(u-i)*((a-b)/(u-i)))+j by unfold l; ring,Int.emod_add_mul_ediv,
      add_sub_cancel] at eq
    exact eq.symm
  have ht := near l b t small
  rw [reduce,show F l=F a by simpa using reduce 0] at ht
  exact ht


/- Extending the central entry one way and returning from a
larger entry in the other direction cannot create new values
inside the working interval. -/
lemma sandwich_fix {M u v : ℤ} (_pm : 0 < M) (pu : 0 < u) (nv : v < 0)
    (hu : u ≤ 2*M) (hv : -2*M ≤ v)
    (P R T : ℤ → Prop) (sub : ∀ z, R z → T z)
    (up : ∀ z, |z| ≤ 14*M → P z → P (z+u))
    (dn : ∀ z, |z| ≤ 14*M → P z → P (z+v))
    {a b : ℤ} (ha : |a| ≤ 2*M) (hb : |b| ≤ 2*M)
    (inc : ∀ z, P z → R (z+a))
    (out : ∀ z, |z| ≤ 14*M → T z → P (z+b)) :
    ∀ z, |z| ≤ 10*M → T z → R z := by
  obtain ⟨Q,period,valid⟩ := local_period P pu nv (by omega) up dn
  let d := (u-v).toNat
  have hd : (d:ℤ) = u-v := Int.toNat_of_nonneg (by omega)
  rw [← hd] at period
  have pd : 0 < d := by omega
  have loop : Function.Periodic Q (a+b) := by
    apply cyclic_back pd Q period
    apply small_move pd period period
    intro z hz h
    have := abs_add_le z a
    have := abs_add_le (z+a) b
    rw [← add_assoc]
    exact (valid _ (by omega)).mp (out _ (by omega) (sub _ (inc _ ((valid _ (by omega)).mpr h))))
  intro z hz h
  have h₁ := abs_add_le z b
  have h₂ : |z-a| ≤ |z|+|a| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le z (-a)
  have q := (valid _ (by omega)).mp (out _ (by omega) h)
  have e := loop (z-a)
  rw [show z-a+(a+b)=z+b by ring] at e
  have r := inc _ ((valid _ (by omega)).mpr (e.mp q))
  rwa [sub_add_cancel] at r


lemma power_clock {X : Type} {Ss : List (List ℕ)} {c : ℕ}
    (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (R : Bool → SetRel X X) (same : ∀ S ∈ Ss, ∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) :
    ∀ n, c ∣ n → (R true).preimage^[n] = (R false).preimage^[n] := by
  obtain ⟨S,hS,hc,cs⟩ := one
  have eq : (R true).preimage^[c] = (R false).preimage^[c] := by
    funext a
    ext x
    rw [pre_iter,pre_iter]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    constructor
    · intro h
      obtain ⟨n,hn,hw⟩ := (same S hS x y).mp ⟨c,hc,h⟩
      rwa [cs n hn] at hw
    · intro h
      obtain ⟨n,hn,hw⟩ := (same S hS x y).mpr ⟨c,hc,h⟩
      rwa [cs n hn] at hw
  rintro _ ⟨t,rfl⟩
  rw [Function.iterate_mul,Function.iterate_mul,eq]

lemma signed_steps {X : Type} {c k : ℕ} (R : Bool → SetRel X X)
    (sync : ∀ n, c ∣ n → (R true).preimage^[n] = (R false).preimage^[n])
    (s t : X) (yes : s ∈ (R true).preimage^[k] {t})
    (no : s ∉ (R false).preimage^[k] {t}) :
    let W := fun d (n : ℤ) x y => 0 ≤ n ∧ x ∈ (R d).preimage^[n.toNat] {y}
    ∃ f : ℤ → X,
      (¬ W false k (f 0) (f k)) ∧
      (∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ k → W true (j-i) (f i) (f j)) ∧
      (∀ d n m x y z, W d n x y → W d m y z → W d (n+m) x z) ∧
      ∀ n, (c:ℤ) ∣ n → ∀ x y, W true n x y ↔ W false n x y := by
  intro W
  obtain ⟨v,hv,hk,walk⟩ := (chain_realize _ _ _ _).mp yes
  let f := fun i : ℤ => v i.toNat
  refine ⟨f,?_,?_,?_,?_⟩
  · simpa [W,f,hv,hk] using no
  · intro i j h₀ hij hj
    have h := chain_cut walk i.toNat (j-i).toNat (by omega)
    rw [show i.toNat+(j-i).toNat=j.toNat by omega] at h
    exact ⟨by omega,h⟩
  · rintro d n m x y z ⟨hn,ha⟩ ⟨hm,hb⟩
    refine ⟨by omega,?_⟩
    rw [show (n+m).toNat=n.toNat+m.toNat by omega]
    exact (pre_plus _ _ _ _ _).mpr ⟨y,ha,hb⟩
  · intro n h x y
    apply and_congr_right
    intro hn
    have dvd : c ∣ n.toNat := by
      rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg hn]
      exact h
    rw [sync _ dvd]


/- On one long witness, record the alternative lengths as signed
delays. For a backwards switch, take the last s steps of a common
multiple, switch back, then round the resulting segment to a
multiple of c again. -/
set_option maxHeartbeats 1350000 in
lemma signed_delays {X : Type} {Ss : List (List ℕ)} {k c : ℕ} (pc : 0 < c)
    (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (R : Bool → SetRel X X) (x y : X)
    (same : ∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ (R true).preimage^[n] {b}) ↔
      (∃ n ∈ S, a ∈ (R false).preimage^[n] {b}))
    (yes : x ∈ (R true).preimage^[k] {y}) (no : x ∉ (R false).preimage^[k] {y}) :
    ∃ P : ℤ → ℤ → ℤ → Prop,
      (¬ P 0 k 0) ∧
      (∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ k → (c:ℤ) ∣ j-i → P i j 0) ∧
      (∀ i j l z w, P i j z → P j l w → P i l (z+w)) ∧
      (∀ i j z a b, P i j z → 0 ≤ a → a ≤ i → i ≤ j → j ≤ b → b ≤ k →
        (((c:ℤ) ∣ i-a ∧ (c:ℤ) ∣ b-j) ∨
        ((c:ℤ) ∣ j-i+z ∧ (c:ℤ) ∣ b-a+z)) → P a b z) ∧
      ∀ S ∈ Ss, ∀ s ∈ S, ∀ a : ℤ, 0 ≤ a → a+s+c ≤ k →
        (∃ t ∈ S, ∀ b : ℤ, a+s+c ≤ b → b ≤ k → (c:ℤ) ∣ b-a-s → P a b ((t:ℤ)-s)) ∧
        (∃ t ∈ S, ∀ b : ℤ, a+s+c ≤ b → b ≤ k → (c:ℤ) ∣ b-a+t → P a b ((t:ℤ)-s)) := by
  let W := fun d (n : ℤ) u v => 0 ≤ n ∧ u ∈ (R d).preimage^[n.toNat] {v}
  obtain ⟨f,bad,line,add,sync⟩ := signed_steps R (power_clock one R same) x y yes no
  let P := fun i j z : ℤ => W false (j-i+z) (f i) (f j)
  have w (d) (n : ℕ) (x y) : W d n x y ↔ x ∈ (R d).preimage^[n] {y} := by simp [W]
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · simpa only [P,sub_zero,add_zero] using bad
  · intro i j hi he hj hc
    unfold P
    rw [add_zero]
    exact (sync _ hc _ _).mp (line _ _ hi he hj)
  · intro i j l z r a b
    unfold P at a b ⊢
    rw [show l-i+(z+r)=(j-i+z)+(l-j+r) by ring]
    exact add _ _ _ _ _ _ a b
  · intro i j z a b h lo left mid right hi hcase
    have l := line a i lo left (by omega)
    have r := line j b (by omega) right hi
    unfold P at h ⊢
    rcases hcase with ⟨ca,cb⟩ | ⟨ct,cu⟩
    · rw [show b-a+z=i-a+(j-i+z)+(b-j) by ring]
      exact add _ _ _ _ _ _ (add _ _ _ _ _ _ ((sync _ ca _ _).mp l) h) ((sync _ cb _ _).mp r)
    · apply (sync _ cu _ _).mp
      rw [show b-a+z=i-a+(j-i+z)+(b-j) by ring]
      exact add _ _ _ _ _ _ (add _ _ _ _ _ _ l ((sync _ ct _ _).mpr h)) r
  intro S hS s hs a pa room
  constructor
  · have e := line a (a+s) pa (by omega) (by omega)
    rw [add_sub_cancel_left] at e
    obtain ⟨t,ht,ht'⟩ := (same S hS _ _).mp ⟨s,hs,(w true s _ _).mp e⟩
    refine ⟨t,ht,?_⟩
    intro b kl hi hc
    have dv : (c:ℤ) ∣ b-(a+s) := by rwa [show b-(a+s)=b-a-s by ring]
    have q := (sync _ dv _ _).mp (line (a+s) b (by omega) (by omega) hi)
    unfold P
    rw [show b-a+((t:ℤ)-s)=t+(b-(a+s)) by ring]
    exact add _ _ _ _ _ _ ((w false t _ _).mpr ht') q
  · let u := (s:ℤ)+ (-(s:ℤ))%c
    have le : (s:ℤ) ≤ u := le_add_of_nonneg_right (Int.emod_nonneg _ (by omega))
    have lt : u < (s:ℤ)+c :=
      add_lt_add_right (Int.emod_lt_of_pos _ (by omega : (0:ℤ) < c)) _
    have dv : (c:ℤ) ∣ u := by
      refine ⟨-((-(s:ℤ))/c),?_⟩
      have := Int.emod_add_mul_ediv (-(s:ℤ)) c
      unfold u
      linarith
    have e := line a (a+u) pa (by omega) (by omega)
    rw [add_sub_cancel_left] at e
    have p := ((sync _ dv _ _).mp e).2
    rw [show u.toNat=(u-s).toNat+s by omega] at p
    obtain ⟨t,h₁,h₂⟩ := (pre_plus _ _ _ _ _).mp p
    obtain ⟨r,hr,hr'⟩ := (same S hS _ _).mpr ⟨s,hs,h₂⟩
    refine ⟨r,hr,?_⟩
    intro b kl hi hc
    have d : (c:ℤ) ∣ r+(b-(a+u)) := by
      rw [show (r:ℤ)+(b-(a+u))=b-a+r-u by ring]
      exact dvd_sub hc dv
    have q := (sync _ d _ _).mp (add _ _ _ _ _ _ ((w true r _ _).mpr hr')
      (line (a+u) b (by omega) (by omega) hi))
    unfold P
    rw [show b-a+((r:ℤ)-s)=(u-s)+(r+(b-(a+u))) by ring]
    exact add false (u-s) _ _ _ _ ⟨by omega,h₁⟩ q


/- Repeat one extreme move for c phases. No cancellation is
possible, and at the crossing the delay is strictly nonzero. -/
lemma extreme_cycle_ar {Ss : List (List ℕ)} {k c : ℕ} (pc : 0 < c) {m B : ℤ}
    (pm : 0 < m) (width : m ≤ B)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k) (A : ℤ → ℤ → ℤ → Prop)
    (cyc : Function.Periodic A c) (b : ℤ)
    (low : ¬ A 0 b 0) (high : A k b 0)
    (step : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ, ∃ t ∈ S,
      ∀ j z, |z|+m ≤ B → A (i+s) j z → A i j (z+((t:ℤ)-s)))
    (early : Bool) :
    ∃ i v : ℤ, |v| ≤ c*m ∧ (if early then 0 < v else v < 0) ∧
      ∀ j z, |z|+c*m ≤ B → A i j z → A i j (z+v) := by
  obtain ⟨S,hS,s,hs,extremal,i,yes,no⟩ := cut_of_dvd pc
    (fun S hS s hs => (bounds S hS s hs).1) hd (fun i => A i b 0)
    (fun i => congrArg (fun g : ℤ → ℤ → Prop => g b 0) (cyc i)) low high early
  have bs := bounds _ hS _ hs
  have sign (n : ℕ) (pos : 0 < n) :
      ∃ v : ℤ, |v| ≤ n*m ∧ (if early then 0 < v else v < 0) ∧
      ∀ j z, |z|+n*m ≤ B → A (i+n*(s:ℤ)) j z → A i j (z+v) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases z : n = 0
      · subst n
        obtain ⟨t,ht,move⟩ := step S hS s hs i
        have bt := bounds _ hS _ ht
        have ne : t ≠ s := by
          rintro rfl
          exact no (by simpa using move b 0 (by simpa using width) yes)
        refine ⟨(t:ℤ)-s,?_,?_,?_⟩
        · simp only [Nat.cast_succ,Nat.cast_zero,zero_add,one_mul,abs_le]
          omega
        · have hv := extremal t ht
          cases early <;> simp only [if_true,Bool.false_eq_true,if_false] at hv ⊢ <;> omega
        · simpa using move
      obtain ⟨v,hv,sv,push⟩ := ih (by omega)
      obtain ⟨t,ht,move⟩ := step S hS s hs (i+n*(s:ℤ))
      have bt := bounds _ hS _ ht
      have h' : |(t:ℤ)-s| ≤ m := abs_le.mpr (by omega)
      refine ⟨(t:ℤ)-s+v,?_,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        have := abs_add_le ((t:ℤ)-s) v
        omega
      · have h := extremal t ht
        cases early <;> simp only [if_true,Bool.false_eq_true,if_false] at h sv ⊢ <;> omega
      intro j a ha hh
      rw [Nat.cast_succ,add_mul,one_mul] at ha
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hh
      rw [← add_assoc]
      have := abs_add_le a ((t:ℤ)-s)
      have := mul_nonneg (show (0:ℤ) ≤ n by omega) pm.le
      exact push _ _ (by omega) (move _ _ (by omega) hh)
  obtain ⟨v,hv,sign,act⟩ := sign c pc
  rw [mul_comm (c:ℤ) (s:ℤ),cyc.nat_mul s i] at act
  exact ⟨i,v,hv,sign,act⟩

/- One cycle is taken on the left and one on the right, so both
translations act at their intersection without any connecting cost. -/
set_option maxHeartbeats 1200000 in
lemma two_cycles_ar {Ss : List (List ℕ)} {k c : ℕ} (pc : 0 < c) {m B : ℤ}
    (pm : 0 < m) (room : 10*(c*m) ≤ B)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k)
    (A : ℤ → ℤ → ℤ → Prop) (cx : Function.Periodic A c)
    (cy : ∀ i, Function.Periodic (A i) c)
    (low : ¬ A 0 k 0) (high : ∀ i, A i i 0)
    (lf : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ, ∃ t ∈ S,
      ∀ j z, |z|+m ≤ B → A (i+s) j z → A i j (z+((t:ℤ)-s)))
    (rf : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j : ℤ, ∃ t ∈ S,
      ∀ i z, |z|+m ≤ B → A i j z → A i (j+s) (z+((t:ℤ)-s))) :
    ∃ d : ℕ, 0 < d ∧ (d:ℤ) ≤ 2*(c*m) ∧
      ∃ V : ℤ → ℤ → ℤ → Prop, (∀ i j, Function.Periodic (V i j) d) ∧
        (∀ i j z, |z|+5*(c*m) ≤ B → (A i j z ↔ V i j z)) ∧
        ∀ i j a b u, |u| ≤ 2*(c*m) →
          (∀ z, |z|+2*(c*m) ≤ B → A i j z → A a b (z+u)) →
          ∀ z, V i j z ↔ V a b (z+u) := by
  let C := (c:ℤ)*m
  have mc : m ≤ C := le_mul_of_one_le_left pm.le (by omega)
  have width : m ≤ B := by unfold C at mc; omega
  let R := fun i j : ℤ => A j (k-i)
  have cr : Function.Periodic R c := by
    intro i
    funext j
    unfold R
    rw [show (k:ℤ)-(i+c)=k-i+ -(c:ℤ) by ring, (cy j).neg]
  have rs : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ, ∃ t ∈ S,
      ∀ j z, |z|+m ≤ B → R (i+s) j z → R i j (z+((t:ℤ)-s)) := by
    intro S hS s hs i
    obtain ⟨t,ht,mv⟩ := rf S hS s hs (k-(i+s))
    rw [show (k:ℤ)-(i+s)+s=k-i by ring] at mv
    exact ⟨t,ht,mv⟩
  have delta (S) (hS : S ∈ Ss) (s t) (hs : s ∈ S) (ht : t ∈ S) : |(t:ℤ)-s| ≤ m := by
    have := bounds S hS s hs
    have := bounds S hS t ht
    exact abs_le.mpr (by omega)
  obtain ⟨a,u,hu,pu,up⟩ := extreme_cycle_ar pc pm width bounds hd A cx k low (high k) lf true
  obtain ⟨b,v,hv,nv,dn⟩ := extreme_cycle_ar pc pm width bounds hd R cr 0
    (by simpa only [R,sub_zero] using low) (by simpa only [R,sub_self] using high 0) rs false
  let P := fun x : ℤ × ℤ => A x.1 x.2
  have go (x y : ℤ × ℤ) : ∃ a : ℤ, |a| ≤ 2*C ∧
      ∀ z, |z|+2*C ≤ B → P x z → P y (z+a) := by
    obtain ⟨p,hp,h⟩ := short_routes prim pc pm.le A cx (B := B) (by
      intro S hS s hs i
      obtain ⟨t,ht,move⟩ := lf S hS s hs i
      exact ⟨_,delta _ hS s t hs ht,move⟩) y.1 x.1
    obtain ⟨q,hq,g⟩ := short_routes prim pc pm.le R cr (B := B) (by
      intro S hS s hs i
      obtain ⟨t,ht,move⟩ := rs S hS s hs i
      exact ⟨_,delta _ hS s t hs ht,move⟩) (k-y.2) (k-x.2)
    simp only [R,sub_sub_cancel] at g
    unfold C
    refine ⟨p+q,?_,?_⟩
    · have := abs_add_le p q
      omega
    intro z hz h'
    have := abs_add_le z p
    rw [← add_assoc]
    exact g y.1 _ (by omega) (h x.2 z (by omega) h')
  obtain ⟨d,pd,bd,V,per,val,mv⟩ := periodic_table P (a,k-b) (lt_of_lt_of_le pm mc)
    room (show 0 < u from pu) (le_of_abs_le hu) (show v < 0 from nv)
    (abs_le.mp hv).1 (up (k-b)) (dn a) go
  exact ⟨d,pd,bd,fun i j => V (i,j),fun i j => per (i,j),
    fun i j => val (i,j), fun i j a b => mv (i,j) (a,b)⟩

lemma extremal_access_ar {Ss : List (List ℕ)} {c target : ℕ} (pc : 0 < c)
    (hp : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ target) (early : Bool)
    (a b : ℤ) (ab : a=0 ∧ b=target ∨ a=target ∧ b=0)
    (q : ℤ → Prop) (cyc : Function.Periodic q c) (start : q a)
    (step : ∀ S ∈ Ss, ∀ s ∈ S, (∀ t ∈ S, if early then 0 ≤ (t:ℤ)-s else (t:ℤ)-s ≤ 0) →
      ∀ i, q i → q (i+s)) : q b := by
  by_contra no
  let Q := fun i => if a=0 then ¬q i else q i
  have per : Function.Periodic Q c := by intro i; simp only [Q,cyc i]
  have lo : ¬ Q 0 := by
    unfold Q
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> grind
  have hi : Q target := by
    unfold Q
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> grind
  obtain ⟨S,hS,s,hs,extreme,i,yes,miss⟩ := cut_of_dvd pc hp hd Q per lo hi early
  have p := cyclic_back pc q cyc s (step S hS s hs (by
    intro t ht
    have h := extreme t ht
    cases early <;> simp only [Bool.false_eq_true,if_true,if_false] at h ⊢ <;> omega))
  exact miss (by simpa only [Q,p i] using yes)

/- The minimum view lengths give a trip from phase zero to the
target phase and back. Every delay incurred is nonnegative and
the return must be strict. The maximum lengths give the other
direction. The switches can differ at every step. -/
set_option maxHeartbeats 1100000 in
lemma timed_cycle_ar {Ss : List (List ℕ)} {c target : ℕ} (pc : 0 < c) {m : ℤ} (pm : 0 < m)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ target) (A : ℕ → ℤ → ℤ → Prop)
    (cyc : ∀ n, Function.Periodic (A n) c)
    (inc : ∀ n, n<2*c → ∀ i z, A n i z → A (n+1) i z)
    (mv : ∀ n, n<2*c → ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ,
      ∃ t ∈ S, ∀ z, A n (i+s) z → A (n+1) i (z+((t:ℤ)-s)))
    (low : ¬ A (2*c) 0 0) (high : A c target 0) (early : Bool) :
    ∃ u : ℤ, (if early then 0<u else u<0) ∧ |u|≤2*(c*m) ∧
      ∀ z, A 0 0 z → A (2*c) 0 (z+u) := by
  let J := fun x : ℤ => if early then 0≤x else x≤0
  have zero : J 0 := by simp [J]
  have add (x y) (u : J x) (v : J y) : J (x+y) := by
    unfold J at *
    split_ifs at * <;> omega
  have ext := extremal_access_ar pc (fun S hS s hs => (bounds S hS s hs).1) hd early
  obtain ⟨a,ha,ja,go⟩ := timed_route pc pm bounds A cyc
    (fun n h => inc n (by omega)) (fun n h => mv n (by omega)) 0 target J zero add
    (ext _ _ (Or.inl ⟨rfl,rfl⟩))
  obtain ⟨b,hb,jb,back⟩ := timed_route pc pm bounds (fun n => A (c+n)) (fun n => cyc _)
    (fun n h => inc (c+n) (by omega)) (fun n h => mv (c+n) (by omega)) target 0 J zero add
    (ext _ _ (Or.inr ⟨rfl,rfl⟩))
  rw [Nat.add_zero,← two_mul] at back
  have nz : b ≠ 0 := by
    rintro rfl
    exact low (back 0 high)
  refine ⟨a+b,?_,?_,?_⟩
  · unfold J at ja jb
    split_ifs at * <;> omega
  · have := abs_add_le a b
    omega
  · intro z h
    rw [← add_assoc]
    exact back _ (go _ h)

/- Stabilizing just one entry over a short sequence of expanding
windows forces the entire table to stabilize halfway through it. -/
set_option maxHeartbeats 1900000 in
lemma one_entry_ar {Ss : List (List ℕ)} {c target : ℕ} (pc : 0 < c) {m : ℤ} (pm : 0 < m)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ target) (A : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (cx : ∀ n p, Function.Periodic (A n p) c)
    (cy : ∀ n p i, Function.Periodic (A n p i) c)
    (mono : ∀ n p a b, n≤a → p≤b → a≤2*c+1 → b≤2*c+1 →
      ∀ i j z, A n p i j z → A a b i j z)
    (lf : ∀ n p, n<2*c+1 → p≤2*c+1 → ∀ S ∈ Ss, ∀ s ∈ S, ∀ i j : ℤ,
      ∃ t ∈ S, ∀ z, A n p (i+s) j z → A (n+1) p i j (z+((t:ℤ)-s)))
    (rf : ∀ n p, n≤2*c+1 → p<2*c+1 → ∀ S ∈ Ss, ∀ s ∈ S, ∀ i j : ℤ,
      ∃ t ∈ S, ∀ z, A n p i j z → A n (p+1) i (j+s) (z+((t:ℤ)-s)))
    (low : ¬ A (2*c) 0 0 target 0)
    (high : A c 0 target target 0)
    (fix : ∀ z, |z|≤16*(c*m) → A (2*c+1) (2*c+1) 0 target z → A 0 0 0 target z) :
    ∀ i j z, |z|≤10*(c*m) → A (c+1) (c+1) i j z → A c c i j z := by
  let M := (c:ℤ)*m
  have pos : 0 < M := mul_pos (by omega) pm
  have travel (n) (hn : n ≤ c+1) (i j u v : ℤ) :
      ∃ w : ℤ, |w|≤2*M ∧ ∀ z, A n n i j z → A (n+c) (n+c) u v (z+w) := by
    obtain ⟨a,ha,_,go⟩ := timed_route pc pm bounds (fun l x => A (n+l) n x j)
      (by intro l x; dsimp; rw [cx])
      (fun l h x => mono (n+l) n (n+l+1) n (by omega) le_rfl (by omega) (by omega) x j)
      (fun l h S hS s hs x => lf (n+l) n (by omega) (by omega) S hS s hs x j)
      i u (fun _ => True) trivial (by simp) (prim_access pc prim i u)
    obtain ⟨b,hb,_,back⟩ := timed_route pc pm bounds (fun l y => A (n+c) (n+l) u (-y))
      (by
        intro l y
        dsimp
        rw [show -(y+(c:ℤ)) = -y + -(c:ℤ) by ring,(cy _ _ _).neg])
      (fun l h y => mono (n+c) (n+l) (n+c) (n+l+1) le_rfl (by omega) (by omega)
        (by omega) u (-y))
      (by
        intro l h S hS s hs y
        have e := rf (n+c) (n+l) (by omega) (by omega) S hS s hs u (-(y+s))
        rw [show -(y+(s:ℤ))+s = -y by ring] at e
        exact e)
      (-j) (-v) (fun _ => True) trivial (by simp) (prim_access pc prim _ _)
    simp only [neg_neg,Nat.add_zero] at go back
    refine ⟨a+b,?_,?_⟩
    · have := abs_add_le a b
      unfold M
      omega
    intro z h
    rw [← add_assoc]
    exact back _ (go _ h)
  have loop := timed_cycle_ar pc pm bounds hd (fun n i => A n 0 i target)
    (by intro n i; dsimp; rw [cx])
    (fun n h i => mono n 0 (n+1) 0 (by omega) le_rfl (by omega) (by omega) i target)
    (fun n h S hS s hs i => lf n 0 (by omega) (by omega) S hS s hs i target)
    low high
  obtain ⟨u,pu,hu,up⟩ := loop true
  obtain ⟨v,nv,hv,dn⟩ := loop false
  have stable (z : ℤ) (hz : |z|≤16*M) (h : A (2*c) 0 0 target z) : A 0 0 0 target z :=
    fix _ hz (mono _ _ _ _ (by omega) (by omega) le_rfl le_rfl _ _ _ h)
  intro i j
  obtain ⟨a,ha,inc⟩ := travel 0 (by omega) 0 target i j
  obtain ⟨b,hb,out⟩ := travel (c+1) le_rfl i j 0 target
  rw [Nat.zero_add] at inc
  rw [show c+1+c=2*c+1 by omega] at out
  refine sandwich_fix pos (show 0<u from pu) (show v<0 from nv)
    (le_of_abs_le hu) (by simpa only [neg_mul,M] using (abs_le.mp hv).1) (A 0 0 0 target) (A c c i j) (A (c+1) (c+1) i j)
    (mono _ _ _ _ (by omega) (by omega) (by omega) (by omega) i j) ?_ ?_ ha hb inc ?_
  · intro z hz h
    have := abs_add_le z u
    exact stable _ (by unfold M at *; omega) (up _ h)
  · intro z hz h
    have := abs_add_le z v
    exact stable _ (by unfold M at *; omega) (dn _ h)
  · intro z hz h
    have := abs_add_le z b
    exact fix _ (by unfold M at *; omega) (out _ h)

set_option maxHeartbeats 1900000 in
lemma entry_plateau_ar {Ss : List (List ℕ)} {c target : ℕ} (pc : 0 < c) {m N : ℕ} (pm : 0 < m)
    (size : (2*c+1)*(32*c*m+2) ≤ N)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ (m:ℤ))
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ target) (A : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (cx : ∀ n p, Function.Periodic (A n p) c)
    (cy : ∀ n p i, Function.Periodic (A n p i) c)
    (mono : ∀ n p a b, n≤a → p≤b → a≤N → b≤N →
      ∀ i j z, A n p i j z → A a b i j z)
    (lf : ∀ n p, n<N → p≤N → ∀ S ∈ Ss, ∀ s ∈ S, ∀ i j : ℤ,
      ∃ t ∈ S, ∀ z, A n p (i+s) j z → A (n+1) p i j (z+((t:ℤ)-s)))
    (rf : ∀ n p, n≤N → p<N → ∀ S ∈ Ss, ∀ s ∈ S, ∀ i j : ℤ,
      ∃ t ∈ S, ∀ z, A n p i j z → A n (p+1) i (j+s) (z+((t:ℤ)-s)))
    (low : ∀ n p, n≤N → p≤N → ¬ A n p 0 target 0)
    (high : ∀ n p, n≤N → p≤N → A n p target target 0) :
    ∃ n, n<N ∧ ∀ i j z, |z|≤10*((c:ℤ)*m) → A (n+1) (n+1) i j z → A n n i j z := by
  let W := 2*c+1
  let B := 16*c*m
  have fit (i : ℕ) (hi : i ≤ 2*B+1) : W*i+W ≤ N := by
    have h : W*(2*B+2) ≤ N := by
      unfold W B
      convert size using 1
      ring
    rw [← Nat.mul_succ]
    exact (Nat.mul_le_mul_left W (by omega)).trans h
  let P := fun i (u : Fin (2*B+1)) => A (W*i) (W*i) 0 target ((u.val:ℤ)-B)
  obtain ⟨i,hi,hfix⟩ := plateau P (2*B+1) (by simp) (by
    intro i hi u
    have h := fit i hi
    unfold P
    rw [Nat.mul_succ]
    exact mono _ _ _ _ (by omega) (by omega) h h _ _ _)
  let n := W*i
  have end' : n+(2*c+1) ≤ N := fit i hi
  have fixed (z : ℤ) (hz : |z|≤16*((c:ℤ)*m)) :
      A (n+(2*c+1)) (n+(2*c+1)) 0 target z → A n n 0 target z := by
    have eq : (B:ℤ)=16*((c:ℤ)*m) := by unfold B; push_cast; ring
    rw [abs_le] at hz
    let u : Fin (2*B+1) := ⟨(z+B).toNat,by omega⟩
    have hu : (u.val:ℤ)-B=z := by dsimp [u]; omega
    have h := hfix u
    unfold P at h
    rw [Nat.mul_succ,hu] at h
    exact h
  refine ⟨n+c,by omega,?_⟩
  have res := one_entry_ar pc (show 0<(m:ℤ) by omega) bounds prim hd (fun a b => A (n+a) (n+b))
    (fun a b => cx _ _) (fun a b => cy _ _) (by
      intro l p a b la pb ha hb
      exact mono _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    (fun l p hl hp => lf _ _ (by omega) (by omega))
    (fun l p hl hp => rf _ _ (by omega) (by omega))
    (low _ _ (by omega) (by omega)) (high _ _ (by omega) (by omega)) fixed
  simpa only [Nat.add_assoc] using res

/- Center a pair of cuts on the witness and move them outwards in
whole multiples of c. Some enlargement preserves the entire finite
table of offsets. This avoids a search for repeated blocks. -/
set_option maxHeartbeats 2600000 in
lemma entry_window_ar {Ss : List (List ℕ)} {c m k N target : ℕ} (pc : 0 < c) (cm : c ≤ m)
    (cap : (2*c+1)*(32*c*m+2) ≤ N) (big : 8*m*N+2*c ≤ k)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m)
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (phase : k ≡ target [MOD c]) (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ target)
    (P : ℤ → ℤ → ℤ → Prop)
    (miss : ¬ P 0 k 0)
    (line : ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ k → (c:ℤ) ∣ j-i → P i j 0)
    (add : ∀ i j l z w, P i j z → P j l w → P i l (z+w))
    (choice : ∀ S ∈ Ss, ∀ s ∈ S, ∀ a : ℤ, 0 ≤ a → a+s+c ≤ k →
        ∃ t ∈ S, ∀ b : ℤ, a+s+c ≤ b → b ≤ k → (c:ℤ) ∣ b-a-s → P a b ((t:ℤ)-s))
    (pad : ∀ i j z a b, P i j z → 0 ≤ a → a ≤ i → i ≤ j → j ≤ b → b ≤ k →
        (((c:ℤ) ∣ i-a ∧ (c:ℤ) ∣ b-j) ∨
        ((c:ℤ) ∣ j-i+z ∧ (c:ℤ) ∣ b-a+z)) → P a b z) :
    ∃ l r L H : ℤ → ℤ,
      Function.Periodic l c ∧ Function.Periodic r c ∧
      (∀ i, (c:ℤ) ∣ l i - i) ∧ (∀ i, (c:ℤ) ∣ r i - i) ∧
      (∀ i, (c:ℤ) ∣ L i - i) ∧ (∀ i, (c:ℤ) ∣ H i - i) ∧
      (∀ i, 0 ≤ L i) ∧ (∀ i, H i ≤ k) ∧
      (∀ i j, L i + m + c ≤ l j) ∧ (∀ i j, r i + m + c ≤ H j) ∧
      (∀ i j, l i ≤ r j) ∧
      ∀ i j z : ℤ, |z| ≤ 10*((c:ℤ)*m) → P (L i) (H j) z → P (l i) (r j) z := by
  let W := (m:ℤ)+2*c+(-(m:ℤ))%c
  have wide : (m:ℤ)+2*c ≤ W := le_add_of_nonneg_right (Int.emod_nonneg _ (by omega))
  have sw : W ≤ 4*(m:ℤ) := by
    have := Int.emod_lt_of_pos (-(m:ℤ)) (show (0:ℤ) < c by omega)
    unfold W
    omega
  have dw : (c:ℤ) ∣ W := by
    refine ⟨2-(-(m:ℤ))/c,?_⟩
    have := Int.emod_add_mul_ediv (-(m:ℤ)) c
    unfold W
    linarith
  let base := (N:ℤ)*W
  have big' : 2*base+2*c ≤ (k:ℤ) := by
    have w := mul_le_mul_of_nonneg_left sw (show (0:ℤ) ≤ (N:ℤ) by omega)
    have h : 8*(m:ℤ)*(N:ℤ)+2*c ≤ k := by exact_mod_cast big
    unfold base
    linarith
  let l := fun (n : ℕ) (i : ℤ) => base-n*W+i%c
  let r := fun (n : ℕ) (i : ℤ) => base+c+n*W+i%c
  have pl (n) : Function.Periodic (l n) c := fun i => by simp [l]
  have pr (n) : Function.Periodic (r n) c := fun i => by simp [r]
  have dm (i : ℤ) : (c:ℤ) ∣ i%c-i := by
    refine ⟨-(i/c),?_⟩
    have := Int.emod_add_mul_ediv i c
    linarith
  have db : (c:ℤ) ∣ base := dvd_mul_of_dvd_right dw _
  have dl (n i) : (c:ℤ) ∣ l n i - i := by
    unfold l
    rw [add_sub_assoc]
    exact dvd_add (dvd_sub db (dvd_mul_of_dvd_right dw _)) (dm i)
  have dr (n i) : (c:ℤ) ∣ r n i - i := by
    unfold r
    rw [add_sub_assoc]
    exact dvd_add (dvd_add (dvd_add db dvd_rfl) (dvd_mul_of_dvd_right dw _)) (dm i)
  have lim (n : ℕ) (hn : n ≤ N) : 0 ≤ (n:ℤ)*W ∧ (n:ℤ)*W ≤ base :=
    ⟨mul_nonneg (by omega) (by omega),mul_le_mul_of_nonneg_right (by omega) (by omega)⟩
  have rem (i : ℤ) : 0 ≤ i%c ∧ i%c < c :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have lo (n) (hn : n ≤ N) (i) : 0 ≤ l n i := by
    have := lim n hn
    have := rem i
    unfold l
    omega
  have top (n) (hn : n ≤ N) (i) : r n i ≤ k := by
    have := lim n hn
    have := rem i
    unfold r
    omega
  have gap (n p) (i j) : l n i ≤ r p j := by
    have := mul_nonneg (show (0:ℤ) ≤ n by omega) (show 0 ≤ W by omega)
    have := rem i
    have := rem j
    have := mul_nonneg (show (0:ℤ) ≤ p by omega) (show 0 ≤ W by omega)
    unfold l r
    omega
  have left (n i j) : l (n+1) i + m + c ≤ l n j := by
    have := rem i
    have := rem j
    unfold l
    rw [Nat.cast_succ,add_mul,one_mul]
    omega
  have right (n i j) : r n i + m + c ≤ r (n+1) j := by
    have := rem i
    have := rem j
    unfold r
    rw [Nat.cast_succ,add_mul,one_mul]
    omega
  let A := fun n p i j => P (l n i) (r p j)
  have bounds (S) (hS : S ∈ Ss) (s) (hs : s ∈ S) : 1 ≤ s ∧ (s:ℤ) ≤ m := by
    have h := bd S hS s hs
    omega
  have mono (n p a b) (na : n≤a) (pb : p≤b) (ha : a≤N) (hb : b≤N)
      (i j z) (h : A n p i j z) : A a b i j z := by
    have la : l a i ≤ l n i := by
      have := mul_le_mul_of_nonneg_right (show (n:ℤ) ≤ a by omega) (show 0≤W by omega)
      unfold l
      omega
    have rb : r p j ≤ r b j := by
      have := mul_le_mul_of_nonneg_right (show (p:ℤ) ≤ b by omega) (show 0≤W by omega)
      unfold r
      omega
    refine pad _ _ _ _ _ h (lo _ ha _) la (gap _ _ _ _) rb (top _ hb _) ?_
    exact Or.inl ⟨phase_same (dl _ _) (dl _ _),phase_same (dr _ _) (dr _ _)⟩
  have lf (n p) (hn : n<N) (hp : p≤N) (S) (hS : S ∈ Ss) (s) (hs : s ∈ S) (i j : ℤ) :
      ∃ t ∈ S, ∀ z, A n p (i+s) j z → A (n+1) p i j (z+((t:ℤ)-s)) := by
    have lm : l (n+1) i+s+c ≤ l n (i+s) := by
      have := left n i (i+s)
      have := bounds S hS s hs
      omega
    have hi := (gap n p (i+s) j).trans (top _ hp _)
    obtain ⟨t,ht,move⟩ := choice S hS s hs _ (lo _ hn i) (lm.trans hi)
    refine ⟨t,ht,?_⟩
    have w := move _ lm hi (by
      simpa only [add_sub_cancel_left] using phase_diff (dl (n+1) i) (dl n (i+s)))
    intro z h
    rw [add_comm z]
    exact add _ _ _ _ _ w h
  have rf (n p) (hn : n≤N) (hp : p<N) (S) (hS : S ∈ Ss) (s) (hs : s ∈ S) (i j : ℤ) :
      ∃ t ∈ S, ∀ z, A n p i j z → A n (p+1) i (j+s) (z+((t:ℤ)-s)) := by
    have rm : r p j+s+c ≤ r (p+1) (j+s) := by
      have := right p j (j+s)
      have := bounds S hS s hs
      omega
    have pl' := (lo n hn i).trans (gap n p i j)
    obtain ⟨t,ht,move⟩ := choice S hS s hs _ pl' (rm.trans (top _ hp _))
    have w := move _ rm (top _ hp _) (by
      simpa only [add_sub_cancel_left] using phase_diff (dr p j) (dr (p+1) (j+s)))
    exact ⟨t,ht,fun z h => add _ _ _ _ _ h w⟩
  have low (n p) (hn : n≤N) (hp : p≤N) (h : A n p 0 target 0) : False := by
    apply miss
    have eq : (k:ℤ)%c = (target:ℤ)%c := by
      exact_mod_cast (show k%c = target%c from phase)
    have eq' : r p target = r p k := by unfold r; rw [eq]
    unfold A at h
    rw [eq'] at h
    refine pad _ _ _ _ _ h le_rfl (lo n hn _) (gap _ _ _ _) (top p hp _) le_rfl (Or.inl ?_)
    exact ⟨dl _ _,by rw [← neg_sub]; exact dvd_neg.mpr (dr _ _)⟩
  have high (n p) (hn : n≤N) (hp : p≤N) : A n p target target 0 :=
    line _ _ (lo n hn _) (gap _ _ _ _) (top p hp _) (phase_same (dl _ _) (dr _ _))
  obtain ⟨n,hn,fix⟩ := entry_plateau_ar pc (by omega) cap bounds prim hd A
    (fun n p i => by simp only [A,pl n i])
    (fun n p i j => by simp only [A,pr p j]) mono lf rf low high
  exact ⟨l n,r n,l (n+1),r (n+1),pl n,pr n,dl n,dr n,dl _,dr _,
    lo _ hn,top _ hn,left n,right n,gap n n,fix⟩


/- Extend the bounded table by periodicity, then use only the
short, aligned entries to extend simultaneous translation. -/
set_option maxHeartbeats 1600000 in
lemma narrow_circle {Ss : List (List ℕ)} {k c : ℕ} (pc : 0 < c) {m B : ℤ}
    (pm : 0 < m) (room : 10*(c*m) ≤ B)
    (bounds : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ (s:ℤ) ≤ m)
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s)
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k)
    {L : ℕ} (bound : 2*(c*m) ≤ L)
    (only : ∀ (Y : Type) (_ : Finite Y), Nat.card Y ≤ L →
      ∀ (U V : SetRel Y Y),
        (∀ R : SetRel Y Y, R=U ∨ R=V →
          (∀ x, ∃! y, (x,y) ∈ R) ∧ (∀ x y, ∃ n : ℕ, x ∈ R.preimage^[n] {y})) →
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ U.preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ V.preimage^[n] {y})) →
        ∀ x y, x ∈ U.preimage^[k] {y} → x ∈ V.preimage^[k] {y})
    (A : ℤ → ℤ → ℤ → Prop) (cx : Function.Periodic A c)
    (cy : ∀ i, Function.Periodic (A i) c)
    (low : ¬ A 0 k 0) (high : ∀ i, A i i 0)
    (lf : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ, ∃ t ∈ S,
      ∀ j z, |z|+m ≤ B → A (i+s) j z → A i j (z+((t:ℤ)-s)))
    (rf : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j : ℤ, ∃ t ∈ S,
      ∀ i z, |z|+m ≤ B → A i j z → A i (j+s) (z+((t:ℤ)-s)))
    (lb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i : ℤ, ∃ t ∈ S,
      ∀ j z, |z|+m ≤ B → A (i-t) j z → A i j (z+((t:ℤ)-s)))
    (rb : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j : ℤ, ∃ t ∈ S,
      ∀ i z, |z|+m ≤ B → A i j z → A i (j-t) (z+((t:ℤ)-s)))
    (trans : ∀ i j z, |z| ≤ B → (c:ℤ) ∣ j-i+z → ∀ a, A i j z → A (i+a) (j+a) z) : False := by
  obtain ⟨d,pd,bd,V,per,val,mv⟩ := two_cycles_ar pc pm room bounds prim hd A cx cy low high lf rf
  have mc : m ≤ (c:ℤ)*m := le_mul_of_one_le_left pm.le (by omega)
  let F := fun i j z : ℤ => V i j (i-j+z)
  have vx (i j z : ℤ) : V (i+c) j z = V i j z := by
    have := mv (i+c) j i j 0 (by rw [abs_zero]; omega) (fun w _ h => by
      rw [add_zero,← cx i]
      exact h) z
    simpa only [add_zero] using propext this
  have px (j z : ℤ) : Function.Periodic (fun i => V i j z) c := fun i => vx i j z
  have delay (i j) : Function.Periodic (F i j) d := by
    intro z
    unfold F
    rw [← add_assoc,per i j]
  have cyc : Function.Periodic F ((d*c:ℕ):ℤ) := by
    intro i
    funext j z
    unfold F
    rw [Nat.cast_mul, show i+(d:ℤ)*c-j+z=i-j+z+c*d by ring, (per _ _).nat_mul c]
    exact (px j (i-j+z)).nat_mul d i
  have near (i j a) (small : |i-j| ≤ 5*(c*m)) : F (i+a) (j+a) 0 ↔ F i j 0 := by
    unfold F
    simp only [add_zero,show i+a-(j+a)=i-j by ring]
    rw [← val _ _ _ (by omega),← val _ _ _ (by omega)]
    refine ⟨fun h => ?_,trans _ _ _ (by omega) (by ring_nf; simp) _⟩
    simpa using trans (i+a) (j+a) (i-j) (by omega) (by ring_nf; simp) (-a) h
  have sync (i j z : ℤ) : F i (j+c) (z+c) = F i j z := by
    have e := mv i (j+c) i j 0 (by rw [abs_zero]; omega) (fun w _ h => by
      rw [add_zero,← cy i j]
      exact h) (i-j+z)
    unfold F
    rw [show i-(j+c)+(z+c)=i-j+z by ring]
    simpa only [add_zero] using propext e
  have ext (i j a b : ℤ) (S) (hS : S ∈ Ss) (s t) (hs : s ∈ S) (ht : t ∈ S)
      (move : ∀ z, |z|+m ≤ B → A i j z → A a b (z+((t:ℤ)-s))) :
      ∀ z, V i j z ↔ V a b (z+((t:ℤ)-s)) := by
    have := bounds _ hS _ hs
    have := bounds _ hS _ ht
    exact mv _ _ _ _ _ (abs_le.mpr (by omega)) (fun z h => move z (by omega))
  have lf' : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i, ∃ t ∈ S, ∀ j z,
      F (i+s) j z ↔ F i j (z+t) := by
    intro S hS s hs i
    obtain ⟨t,ht,move⟩ := lf S hS s hs i
    refine ⟨t,ht,fun j z => ?_⟩
    unfold F
    rw [ext _ _ _ _ S hS s t hs ht (move j)]
    ring_nf
  have lb' : ∀ S ∈ Ss, ∀ s ∈ S, ∀ i, ∃ t ∈ S, ∀ j z,
      F (i-t) j z ↔ F i j (z-s) := by
    intro S hS s hs i
    obtain ⟨t,ht,move⟩ := lb S hS s hs i
    refine ⟨t,ht,fun j z => ?_⟩
    unfold F
    rw [ext _ _ _ _ S hS s t hs ht (move j)]
    ring_nf
  have rb' : ∀ S ∈ Ss, ∀ s ∈ S, ∀ j, ∃ t ∈ S, ∀ i z,
      F i (j-t) z ↔ F i j (z+s) := by
    intro S hS s hs j
    obtain ⟨t,ht,move⟩ := rb S hS s hs j
    refine ⟨t,ht,fun i z => ?_⟩
    unfold F
    rw [ext _ _ _ _ S hS s t hs ht (move i)]
    ring_nf
  have flat := window_flat pc pd pm bd bounds prim F delay cyc sync lf' rb' near
  have le : d ≤ L := by exact_mod_cast bd.trans bound
  refine rows_circle prim F pd (Nat.mul_pos pd pc) delay cyc flat lf' lb' rb' ?_ ?_
    (fun Y f hy => only Y f (hy.trans le))
  · unfold F
    simp only [sub_self,add_zero]
    exact (val _ _ _ (by rw [abs_zero]; omega)).mp (high k)
  · unfold F
    rw [sub_add_cancel]
    exact fun h => low ((val _ _ _ (by rw [abs_zero]; omega)).mpr h)

/- Large targets, in the case of primitive input lengths.
Use two independently extensible ends of the distinguished walk. -/
set_option maxHeartbeats 2200000 in
lemma primitive_circle {X : Type} {Ss : List (List ℕ)} {k m c : ℕ} (pc : 0 < c)
    (cm : c ≤ m) (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m)
    (big : 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k)
    {target : ℕ} (phase : k ≡ target [MOD c]) (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ target)
    (only : ∀ (Y : Type) (_ : Finite Y), Nat.card Y ≤ 2*c*m →
      ∀ (U V : SetRel Y Y),
        (∀ R : SetRel Y Y, R=U ∨ R=V →
          (∀ x, ∃! y, (x,y) ∈ R) ∧ (∀ x y, ∃ n : ℕ, x ∈ R.preimage^[n] {y})) →
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ U.preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ V.preimage^[n] {y})) →
        ∀ x y, x ∈ U.preimage^[target] {y} → x ∈ V.preimage^[target] {y})
    (R : Bool → SetRel X X) (x y : X)
    (same : ∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ (R true).preimage^[n] {b}) ↔
      (∃ n ∈ S, a ∈ (R false).preimage^[n] {b}))
    (yes : x ∈ (R true).preimage^[k] {y}) (no : x ∉ (R false).preimage^[k] {y})
    (prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s) : False := by
  let B := 10*((c:ℤ)*m)
  obtain ⟨P,miss,line,add,pad,choice⟩ := signed_delays pc one R x y same yes no
  obtain ⟨l,r,L,H,pl,pr,dl,dr,dL,dH,lo,hi,left,right,gap,fix⟩ :=
    entry_window_ar pc cm le_rfl big bd prim phase hd P miss line add
      (fun S hS s hs i hi hb => (choice S hS s hs i hi hb).1) pad
  let A := fun i j => P (l i) (r j)
  have lx (i j) : L i ≤ l j := by have := left i j; omega
  have ry (i j) : r i ≤ H j := by have := right i j; omega
  have lo' (i) : 0 ≤ l i := (lo i).trans (lx i i)
  have hi' (i) : r i ≤ k := (ry i i).trans (hi i)
  have low : ¬ A 0 k 0 := by
    intro h
    refine miss (pad _ _ _ _ _ h le_rfl (lo' 0) (gap _ _) (hi' k) le_rfl (Or.inl ?_))
    exact ⟨dl _,by rw [← neg_sub]; exact dvd_neg.mpr (dr _)⟩
  have missTarget : ¬ A 0 target 0 := by
    have per : Function.Periodic (A 0) c := fun i => by simp only [A,pr i]
    have eq : (k:ℤ)%c = (target:ℤ)%c := by
      exact_mod_cast (show k%c = target%c from phase)
    rw [← periodic_mod per (target:ℤ), ← eq, periodic_mod per k]
    exact low
  have high (i) : A i i 0 :=
    line _ _ (lo' i) (gap _ _) (hi' i) (phase_same (dl i) (dr i))
  have passL (i u v) (hv : |v| ≤ (m:ℤ)) (h : P (L i) (l u) v) :
      ∀ j z, |z|+(m:ℤ) ≤ B → A u j z → A i j (z+v) := by
    intro j z hz h'
    have := abs_add_le z v
    apply fix _ _ _ (by omega)
    refine pad (L i) (r j) _ _ _ ?_ (lo _) le_rfl ((lx i u).trans (gap u j))
      (ry j j) (hi _) (Or.inl ⟨by simp,phase_same (dr j) (dH j)⟩)
    rw [add_comm z v]
    exact add _ _ _ _ _ h h'
  have passR (j u v) (hv : |v| ≤ (m:ℤ)) (h : P (r j) (H u) v) :
      ∀ i z, |z|+(m:ℤ) ≤ B → A i j z → A i u (z+v) := by
    intro i z hz h'
    have := abs_add_le z v
    apply fix _ _ _ (by omega)
    exact pad (l i) (H u) _ _ _ (add _ _ _ _ _ h' h) (lo _) (lx i i)
      ((gap i j).trans (ry j u)) le_rfl (hi _) (Or.inl ⟨phase_same (dL i) (dl i),by simp⟩)
  have cost (S) (hS : S ∈ Ss) (s t) (hs : s ∈ S) (ht : t ∈ S) : |(t:ℤ)-s| ≤ m := by
    have := bd S hS s hs
    have := bd S hS t ht
    exact abs_le.mpr (by omega)
  have lm (S) (hS : S ∈ Ss) (s) (hs : s ∈ S) i j : L i+s+c ≤ l j := by
    have := left i j
    have := bd S hS s hs
    omega
  have rm (S) (hS : S ∈ Ss) (s) (hs : s ∈ S) i j : r i+s+c ≤ H j := by
    have := right i j
    have := bd S hS s hs
    omega
  refine narrow_circle pc (m := m) (B:=B) (by omega) le_rfl
    (fun S hS s hs => ⟨(bd _ hS _ hs).1,by have := (bd _ hS _ hs).2; omega⟩)
    prim hd (L:=2*c*m) (by push_cast; exact le_of_eq (by ring)) only A (fun i => by simp only [A,pl i]) (fun i j => by simp only [A,pr j])
    missTarget high ?_ ?_ ?_ ?_ ?_
  · intro S hS s hs i
    obtain ⟨t,ht,go⟩ := (choice S hS s hs (L i) (lo _)
      ((lm _ hS _ hs i i).trans ((gap i i).trans (hi' i)))).1
    refine ⟨t,ht,passL _ _ _ (cost _ hS _ _ hs ht) (go _ (lm _ hS _ hs _ _)
      ((gap _ i).trans (hi' i)) ?_)⟩
    simpa only [add_sub_cancel_left] using phase_diff (dL i) (dl (i+s))
  · intro S hS s hs j
    obtain ⟨t,ht,go⟩ := (choice S hS s hs (r j) ((lo' j).trans (gap _ _))
      ((rm _ hS _ hs j j).trans (hi j))).1
    refine ⟨t,ht,passR _ _ _ (cost _ hS _ _ hs ht) (go _ (rm _ hS _ hs _ _) (hi _) ?_)⟩
    simpa only [add_sub_cancel_left] using phase_diff (dr j) (dH (j+s))
  · intro S hS s hs i
    obtain ⟨t,ht,go⟩ := (choice S hS s hs (L i) (lo _)
      ((lm _ hS _ hs i i).trans ((gap i i).trans (hi' i)))).2
    refine ⟨t,ht,passL _ _ _ (cost _ hS _ _ hs ht) (go _ (lm _ hS _ hs _ _)
      ((gap _ i).trans (hi' i)) ?_)⟩
    rw [show l (i-t)-L i+t=l (i-t)-L i-(i-t-i) by ring]
    exact phase_diff (dL i) (dl (i-t))
  · intro S hS s hs j
    obtain ⟨t,ht,go⟩ := (choice S hS s hs (r j) ((lo' j).trans (gap _ _))
      ((rm _ hS _ hs j j).trans (hi j))).2
    refine ⟨t,ht,passR _ _ _ (cost _ hS _ _ hs ht) (go _ (rm _ hS _ hs _ _) (hi _) ?_)⟩
    rw [show H (j-t)-r j+t=H (j-t)-r j-(j-t-j) by ring]
    exact phase_diff (dr j) (dH (j-t))
  · intro i j z hz align a h
    apply fix _ _ z hz
    refine pad _ _ _ _ _ h (lo _) (lx _ _) (gap _ _) (ry _ _) (hi _) (Or.inr ⟨?_,?_⟩)
    · rw [show r j-l i+z=r j-l i-(j-i)+(j-i+z) by ring]
      exact dvd_add (phase_diff (dl _) (dr _)) align
    · rw [show H (j+a)-L (i+a)+z=H (j+a)-L (i+a)-(j+a-(i+a))+(j-i+z) by ring]
      exact dvd_add (phase_diff (dL _) (dH _)) align


/- Slow a graph down by any integer factor. The number of genuine
steps is the number of complete turns of the added phase. -/
lemma cycle_slow {X : Type} (A : SetRel X X) {d : ℕ} (pd : 0 < d)
    (cy : (∀ x, ∃! y, (x,y) ∈ A) ∧ (∀ x y, ∃ n : ℕ, x ∈ A.preimage^[n] {y})) :
    ∃ G : SetRel (X × Fin d) (X × Fin d), ((∀ x, ∃! y, (x,y) ∈ G) ∧ (∀ x y, ∃ n : ℕ, x ∈ G.preimage^[n] {y})) ∧
      ∀ n x y,
      x ∈ G.preimage^[d*n] {y} ↔ x.2 = y.2 ∧ x.1 ∈ A.preimage^[n] {y.1} := by
  let T := fun n (x y : X × Fin d) => ∃ t, x.2.val+n = y.2.val+d*t ∧
    x.1 ∈ A.preimage^[t] {y.1}
  let G : SetRel (X × Fin d) (X × Fin d) := {p | T 1 p.1 p.2}
  have unique (x y : Fin d) (n t : ℕ) (h : x.val+d*n = y.val+d*t) : x = y ∧ n = t := by
    have a := congrArg (fun u => u%d) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at a
    exact ⟨Fin.ext a,Nat.eq_of_mul_eq_mul_left pd (by omega)⟩
  have all (n x y) : x ∈ G.preimage^[n] {y} ↔ T n x y := by
    induction n generalizing y with
    | zero =>
      change x = y ↔ _
      constructor
      · rintro rfl
        exact ⟨0,by simp,rfl⟩
      · rintro ⟨t,h,p⟩
        obtain ⟨eq,rfl⟩ := unique x.2 y.2 0 t (by simpa using h)
        exact Prod.ext p eq
    | succ n ih =>
      rw [pre_plus]
      constructor
      · rintro ⟨u,hu,h⟩
        obtain ⟨a,ha,wa⟩ := (ih u).mp hu
        obtain ⟨b,hb,wb⟩ := (show T 1 u y by
          simpa only [Function.iterate_one,SetRel.mem_preimage,
            Set.mem_singleton_iff,exists_eq_left,G,Set.mem_ofPred_eq] using h)
        exact ⟨a+b,by rw [Nat.mul_add]; omega,(pre_plus _ _ _ _ _).mpr ⟨u.1,wa,wb⟩⟩
      · rintro ⟨t,h,ht⟩
        let a := (x.2.val+n)/d
        let i : Fin d := ⟨(x.2.val+n)%d,Nat.mod_lt _ pd⟩
        have ha : x.2.val+n = i.val+d*a := (Nat.mod_add_div _ _).symm
        have at' : a ≤ t := by
          by_contra! bad
          have := Nat.mul_le_mul_left d (show t.succ ≤ a from bad)
          rw [Nat.mul_succ] at this
          omega
        have p : x.1 ∈ A.preimage^[a+(t-a)] {y.1} := by rwa [Nat.add_sub_of_le at']
        obtain ⟨z,hz,zt⟩ := (pre_plus _ _ _ _ _).mp p
        refine ⟨(z,i),(ih _).mpr ⟨a,ha,hz⟩,(unroll_one G 0 _ _).mpr ⟨y,?_,rfl⟩⟩
        exact ⟨t-a,by
          change i.val+1 = y.2.val + d*(t-a)
          rw [Nat.mul_sub]
          have := Nat.mul_le_mul_left d at'
          omega,zt⟩
  have posPath (x y : X) : ∃ t, 1 ≤ t ∧ x ∈ A.preimage^[t] {y} := by
    obtain ⟨u,h,_⟩ := cy.1 x
    obtain ⟨n,w⟩ := cy.2 u y
    exact ⟨n+1,by omega,(unroll_one A n x y).mpr ⟨u,h,w⟩⟩
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · intro x
    have walk (t : ℕ) (ht : t≤1) : ∃! y, x.1 ∈ A.preimage^[t] {y} := by
      rcases show t=0 ∨ t=1 by omega with rfl | rfl
      · exact ⟨_,rfl,fun _ e => Eq.symm e⟩
      · simpa only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,
          exists_eq_left] using cy.1 x.1
    let i : Fin d := ⟨(x.2.val+1)%d,Nat.mod_lt _ pd⟩
    let t := (x.2.val+1)/d
    have h : x.2.val+1 = i.val+d*t := (Nat.mod_add_div _ _).symm
    have ht : t ≤ 1 := by
      by_contra! big
      have := Nat.mul_le_mul_left d (show 2 ≤ t by omega)
      omega
    obtain ⟨y,w,det⟩ := walk t ht
    refine ⟨(y,i),⟨t,h,w⟩,?_⟩
    rintro z ⟨a,e,p⟩
    obtain ⟨eq,rfl⟩ := unique z.2 i a t (e.symm.trans h)
    exact Prod.ext (det _ p) eq
  · intro x y
    obtain ⟨t,ht,h⟩ := posPath x.1 y.1
    have := Nat.mul_le_mul_left d ht
    exact ⟨y.2.val+d*t-x.2.val,(all _ _ _).mpr ⟨t,by omega,h⟩⟩
  intro n x y
  rw [all]
  constructor
  · rintro ⟨t,h,p⟩
    obtain ⟨e,rfl⟩ := unique _ _ _ _ h
    exact ⟨e,p⟩
  · rintro ⟨e,p⟩
    exact ⟨n,by rw [e],p⟩


lemma factor_circle {Ss : List (List ℕ)} {c m k d : ℕ} (pd : 0 < d)
    (dvd : ∀ S ∈ Ss, ∀ s ∈ S, d ∣ s)
    (ext : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k)
    (only : ∀ (Y : Type) (_ : Finite Y), Nat.card Y ≤ 2*c*m →
      ∀ (U V : SetRel Y Y),
        (∀ R : SetRel Y Y, R=U ∨ R=V →
          (∀ x, ∃! y, (x,y) ∈ R) ∧ (∀ x y, ∃ n : ℕ, x ∈ R.preimage^[n] {y})) →
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ U.preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ V.preimage^[n] {y})) →
        ∀ x y, x ∈ U.preimage^[k] {y} → x ∈ V.preimage^[k] {y}) :
    d ∣ k ∧
    (∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ (Ss.map (fun S => S.map (· / d))), ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k/d) ∧
    (∀ (Y : Type) (_ : Finite Y), Nat.card Y ≤ 2*(c/d)*(m/d) →
      ∀ (U V : SetRel Y Y),
        (∀ R : SetRel Y Y, R=U ∨ R=V →
          (∀ x, ∃! y, (x,y) ∈ R) ∧ (∀ x y, ∃ n : ℕ, x ∈ R.preimage^[n] {y})) →
        (∀ S ∈ (Ss.map (fun S => S.map (· / d))), ∀ x y, (∃ n ∈ S, x ∈ U.preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ V.preimage^[n] {y})) →
        ∀ x y, x ∈ U.preimage^[k/d] {y} → x ∈ V.preimage^[k/d] {y}) := by
  have dk : d ∣ k := ext true d pd (fun S hS s hs _ => dvd S hS s hs)
  refine ⟨dk,?_,?_⟩
  · intro early a pa ha
    have h : d*a ∣ k := by
      apply ext early _ (Nat.mul_pos pd pa)
      intro S hS s hs hs'
      have dv := ha (S.map (· / d)) (List.mem_map_of_mem hS) (s/d)
        (List.mem_map_of_mem hs) (by
          intro t ht
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
          have := hs' u hu
          split_ifs at * <;> exact Nat.div_le_div_right this)
      conv_rhs => rw [← Nat.mul_div_cancel' (dvd S hS s hs)]
      exact Nat.mul_dvd_mul_left _ dv
    exact (Nat.mul_dvd_mul_iff_left pd).mp (by rwa [Nat.mul_div_cancel' dk])
  intro Y hY card U V cycle agree x y w
  obtain ⟨P,cp,p⟩ := cycle_slow U pd (cycle U (Or.inl rfl))
  obtain ⟨Q,cq,q⟩ := cycle_slow V pd (cycle V (Or.inr rfl))
  let z : Fin d := ⟨0,pd⟩
  have cap : Nat.card (Y × Fin d) ≤ 2*c*m := by
    rw [Nat.card_prod,Nat.card_fin]
    refine (Nat.mul_le_mul_right d card).trans ?_
    rw [mul_assoc (2*(c/d))]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_le_self c d)) (Nat.div_mul_le_self m d)
  have same (S) (hS : S ∈ Ss) (a b : Y × Fin d) :
      (∃ n ∈ S, a ∈ P.preimage^[n] {b}) ↔ (∃ n ∈ S, a ∈ Q.preimage^[n] {b}) := by
    have eq := agree (S.map (· / d)) (List.mem_map_of_mem hS) a.1 b.1
    constructor
    · rintro ⟨l,hl,walk⟩
      rw [← Nat.mul_div_cancel' (dvd S hS l hl),p] at walk
      obtain ⟨n,hn,v⟩ := eq.mp ⟨l/d,List.mem_map_of_mem hl,walk.2⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hn
      refine ⟨u,hu,?_⟩
      rw [← Nat.mul_div_cancel' (dvd S hS u hu),q]
      exact ⟨walk.1,v⟩
    · rintro ⟨l,hl,walk⟩
      rw [← Nat.mul_div_cancel' (dvd S hS l hl),q] at walk
      obtain ⟨n,hn,v⟩ := eq.mpr ⟨l/d,List.mem_map_of_mem hl,walk.2⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hn
      refine ⟨u,hu,?_⟩
      rw [← Nat.mul_div_cancel' (dvd S hS u hu),p]
      exact ⟨walk.1,v⟩
  have goal := only _ inferInstance cap P Q (by rintro W (rfl|rfl); exact cp; exact cq)
    same (x,z) (y,z)
  rw [← Nat.mul_div_cancel' dk,p,q] at goal
  exact (goal ⟨rfl,w⟩).2


lemma strict_limits {Ss : List (List ℕ)} {k : ℕ}
    (bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n < k) (hk : 1 ≤ k)
    (hd : Determines Ss k) (T : Bool → SetRel ℕ ℕ)
    (v : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (T true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (T false).preimage^[n] {y}))
    (t : 0 ∈ (T true).preimage^[k] {1}) (f : 0 ∉ (T false).preimage^[k] {1}) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
    6 ≤ k ∧ (¬ ∀ p, 1≤p → p≤2 → ∃ S ∈ Ss, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n = p ∨ n = p+1) ∧
    ((∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2) → k % 2 = 1 ∧
      (¬ ∀ S ∈ Ss, ∀ l ∈ S, l%2 = 1 → 2*l+1 ≤ k → ∃ r ∈ S, r%2 = 0 ∧ bond l r) ∧
      ¬ ∃ S ∈ Ss, 1 ∈ S ∧ 3 ∈ S ∧ ∀ l ∈ S, l = 1 ∨ l = 3) := by
  have hp : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n := fun S hS n hn => (bounds _ hS _ hn).1
  have sing := needs_singleton hp hk hd
  have cut := cut_by_singletons T v t f
  have parity (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2) : k % 2 = 1 := by
    by_contra h
    exact f (even_swap T v h2 true false k (by omega) 0 1 t)
  let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, l % 2 = 0 ∧ i = a+l ∧ j = b+l
  have unpaired (h2 : ∃ S ∈ Ss, 2 ∈ S ∧ ∀ l ∈ S, l = 2) :
      ¬ ∀ S ∈ Ss, ∀ l ∈ S, l%2 = 1 → 2*l+1 ≤ k → ∃ r ∈ S, r%2 = 0 ∧ bond l r := by
    intro alt
    have bd : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k :=
      fun S hS n hn => ⟨hp _ hS _ hn,(bounds _ hS _ hn).2.le⟩
    exact f (flexible_forces (parity h2) h2 T v
      (flexible_required bd (parity h2) alt hd) 0 1 t)
  have wall := fun odd => phase_barrier hp (k := k) odd hd
  have no_one (S) (hS : S ∈ Ss) (hs : 1 ∈ S) (one : ∀ n ∈ S, n = 1) : False := by
    obtain ⟨g,hg,hc⟩ := cut
    have eq (i : ℕ) (hi : i ≤ k) : g 0 = g i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        exact (ih (by omega)).trans (hc S hS 1 hs one i hi)
    exact hg (eq k le_rfl)
  have three : 3 ≤ k := by
    obtain ⟨S,hS,n,hn,_,only⟩ := sing
    have := bounds S hS n hn
    by_contra small
    have hn' : n = 1 := by omega
    exact no_one S hS (by rwa [← hn']) (fun l hl => (only l hl).trans hn')
  have tint := monochrome_short (p := 1) le_rfl three hp cut hd
  have big : 5 ≤ k := by
    by_contra small
    obtain ⟨S,hS,n,hn,h⟩ := tint
    have hn' := h n hn
    have lo := hp S hS n hn
    have one (l) (hl : l ∈ S) : l = n := by
      have := h l hl
      have := hp S hS l hl
      omega
    rcases show n = 1 ∨ n = 2 by omega with rfl | rfl
    · exact no_one S hS hn one
    · have := parity ⟨S,hS,hn,one⟩
      omega
  have miss : ¬ ∀ p, 1≤p → p≤2 → ∃ S ∈ Ss, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n = p ∨ n = p+1 :=
    fun adj => f (adjacent_forces hp three adj T v sing (Or.inr tint) 0 1 t)
  have six : 6 ≤ k := by
    by_contra smaller
    obtain rfl : k = 5 := by omega
    exact five_lift bounds hd miss T v t f
  refine ⟨six,miss,fun h2 => ⟨parity h2,unpaired h2,?_⟩⟩
  intro pair
  exact f (connected_forces bounds (parity h2) big T v h2 (wall (parity h2))
    (one_three_span (parity h2) pair) 0 1 t)


/- Polynomial threshold, homogeneous under stretching. The argument
is uniform over arbitrary source graphs, including infinite ones. -/
set_option maxHeartbeats 1100000 in
lemma circle_transfer {X : Type} {Ss : List (List ℕ)} {k m c : ℕ} (pc : 0 < c)
    (cm : c ≤ m) (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m)
    (big : 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k)
    {target : ℕ} (phase : k ≡ target [MOD c]) 
    (hd : ∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ target)
    (only : ∀ (Y : Type) (_ : Finite Y), Nat.card Y ≤ 2*c*m →
      ∀ (U V : SetRel Y Y),
        (∀ R : SetRel Y Y, R=U ∨ R=V →
          (∀ x, ∃! y, (x,y) ∈ R) ∧ (∀ x y, ∃ n : ℕ, x ∈ R.preimage^[n] {y})) →
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ U.preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ V.preimage^[n] {y})) →
        ∀ x y, x ∈ U.preimage^[target] {y} → x ∈ V.preimage^[target] {y})
    (R : Bool → SetRel X X) (x y : X)
    (same : ∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ (R true).preimage^[n] {b}) ↔
      (∃ n ∈ S, a ∈ (R false).preimage^[n] {b}))
    (yes : x ∈ (R true).preimage^[k] {y}) (no : x ∉ (R false).preimage^[k] {y}) : False := by
  induction k using Nat.strong_induction_on generalizing Ss c m target R with
  | h k ih =>
    by_cases prim : ∀ a : ℕ, 1 < a → ¬ ∀ S ∈ Ss, ∀ s ∈ S, a ∣ s
    · exact primitive_circle pc cm one bd big phase hd only R x y same yes no prim
    push Not at prim
    obtain ⟨d,pd,dvd⟩ := prim
    obtain ⟨dj,det,newonly⟩ := factor_circle (c:=c) (m:=m) (by omega : 0 < d) dvd hd only
    let T : Bool → SetRel X X := fun e => {p : X × X | p.1 ∈ (R e).preimage^[d] {p.2}}
    have step (e) (n) (u v) : u ∈ (T e).preimage^[n] {v} ↔ u ∈ (R e).preimage^[d*n] {v} := by
      induction n generalizing u with
      | zero => simp
      | succ n ih =>
        rw [unroll_one,Nat.mul_succ,add_comm (d*n),pre_plus]
        exact exists_congr fun z => and_congr_right fun _ => ih z
    let A := fun S : List ℕ => S.map (· / d)
    have through (S) (hS : S ∈ Ss) (a b) (e) :
        (∃ n ∈ A S, a ∈ (T e).preimage^[n] {b}) ↔
        (∃ n ∈ S, a ∈ (R e).preimage^[n] {b}) := by
      constructor
      · rintro ⟨n,hn,h⟩
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hn
        rw [step,Nat.mul_div_cancel' (dvd _ hS _ hu)] at h
        exact ⟨u,hu,h⟩
      · rintro ⟨n,hn,h⟩
        exact ⟨n/d,List.mem_map_of_mem hn,by rwa [step,Nat.mul_div_cancel' (dvd _ hS _ hn)]⟩
    obtain ⟨S,hS,hc,hall⟩ := one
    have dc := dvd _ hS _ hc
    have dk : d ∣ k := by
      rw [Nat.dvd_iff_mod_eq_zero]
      exact (phase.of_dvd dc).trans (Nat.modEq_zero_iff_dvd.mpr dj)
    have newPhase : k/d ≡ target/d [MOD c/d] := by
      have eq : d*(k/d) ≡ d*(target/d) [MOD c] := by
        rwa [Nat.mul_div_cancel' dk,Nat.mul_div_cancel' dj]
      have := Nat.ModEq.cancel_left_div_gcd pc eq
      rwa [Nat.gcd_eq_right dc] at this
    have posdiv (n : ℕ) (pos : 0 < n) (dv : d ∣ n) : 0 < n/d :=
      Nat.div_pos (Nat.le_of_dvd pos dv) (by omega)
    have big' : 8*(m/d)*((2*(c/d)+1)*(32*(c/d)*(m/d)+2))+2*(c/d) ≤ k/d := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [show (8*(m/d)*((2*(c/d)+1)*(32*(c/d)*(m/d)+2))+2*(c/d))*d =
        8*(m/d*d)*((2*(c/d)+1)*(32*(c/d)*(m/d)+2))+2*(c/d*d) by ring]
      apply le_trans _ big
      have := Nat.div_mul_le_self m d
      have := Nat.div_mul_le_self c d
      have := Nat.div_le_self c d
      have := Nat.div_le_self m d
      gcongr
    refine ih (k/d) (Nat.div_lt_self (by omega) pd) (posdiv c pc dc)
      (Nat.div_le_div_right cm) ?_ ?_ big' newPhase det newonly T ?_ ?_ ?_
    · refine ⟨A S,List.mem_map_of_mem hS,List.mem_map_of_mem hc,?_⟩
      intro q hq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      rw [hall _ hu]
    · intro B hB q hq
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hB
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      exact ⟨posdiv u (bd _ hU _ hu).1 (dvd _ hU _ hu),
        Nat.div_le_div_right (bd _ hU _ hu).2⟩
    · intro B hB a b
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hB
      exact (through U hU a b true).trans ((same _ hU a b).trans (through U hU a b false).symm)
    · rwa [step,Nat.mul_div_cancel' dk]
    · rwa [step,Nat.mul_div_cancel' dk]

/- With a singleton, all sufficiently long lengths have a test
on pairs of single directed cycles and two divisibility tests. -/
lemma circle_iff {Ss : List (List ℕ)} {k m c : ℕ} (pc : 0 < c)
    (cm : c ≤ m) (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m)
    (big : 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k) :
    Determines Ss k ↔
    (∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k) ∧
    (∀ (Y : Type) (_ : Finite Y), Nat.card Y ≤ 2*c*m →
      ∀ (U V : SetRel Y Y),
        (∀ R : SetRel Y Y, R=U ∨ R=V →
          (∀ x, ∃! y, (x,y) ∈ R) ∧ (∀ x y, ∃ n : ℕ, x ∈ R.preimage^[n] {y})) →
        (∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ U.preimage^[n] {y}) ↔
          (∃ n ∈ S, x ∈ V.preimage^[n] {y})) →
        ∀ x y, x ∈ U.preimage^[k] {y} → x ∈ V.preimage^[k] {y}) := by
  constructor
  · intro hd
    refine ⟨extreme_dvd (fun S hS s hs => (bd S hS s hs).1) hd,?_⟩
    intro Y hY _ U V _ agree x y w
    by_contra hn
    exact neg_on_finite U V x y agree w hn hd
  rintro ⟨hd,only⟩
  by_contra hn
  obtain ⟨N,E,s,t,hv,ht,hf⟩ := finite_failure hn
  let R : Bool → SetRel (Fin N) (Fin N) := fun d => {z | E d z.1 z.2}
  have w (d : Bool) (n : ℕ) (x y : Fin N) :
      x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one, Walk]
      exact exists_congr fun z => and_congr_right fun _ => ih z
  exact circle_transfer pc cm one bd big (Nat.ModEq.refl _) hd only R s t (fun S hS x y => by
    simp only [w]
    exact hv S hS x y) ((w _ _ _ _).mpr ht) (fun p => hf ((w _ _ _ _).mp p))

lemma residue_transfer {X : Type} {Ss : List (List ℕ)} {k m c : ℕ} (pc : 0 < c)
    (cm : c ≤ m) (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m)
    (big : 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k)
    {target : ℕ} (phase : k ≡ target [MOD c]) (hd : Determines Ss target)
    (R : Bool → SetRel X X) (x y : X)
    (same : ∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ (R true).preimage^[n] {b}) ↔
      (∃ n ∈ S, a ∈ (R false).preimage^[n] {b}))
    (yes : x ∈ (R true).preimage^[k] {y}) (no : x ∉ (R false).preimage^[k] {y}) : False := by
  refine circle_transfer pc cm one bd big phase
    (extreme_dvd (fun S hS s hs => (bd S hS s hs).1) hd) ?_ R x y same yes no
  intro Y hY _ U V _ agree u v w
  by_contra hn
  exact neg_on_finite U V u v agree w hn hd


lemma polynomial_transfer {X : Type} {Ss : List (List ℕ)} {k m c : ℕ} (pc : 0 < c)
    (cm : c ≤ m) (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m)
    (big : 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k)
    (hd : Determines Ss k)
    (R : Bool → SetRel X X) (x y : X)
    (same : ∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ (R true).preimage^[n] {b}) ↔
      (∃ n ∈ S, a ∈ (R false).preimage^[n] {b}))
    (yes : x ∈ (R true).preimage^[k] {y}) (no : x ∉ (R false).preimage^[k] {y}) : False := by
  exact residue_transfer pc cm one bd big (Nat.ModEq.refl k) hd R x y same yes no

lemma det_add {Ss : List (List ℕ)} {a b : ℕ} (da : Determines Ss a) (db : Determines Ss b) :
    Determines Ss (a+b) := by
  intro m E F hv x y
  have path (R : Fin m → Fin m → Prop) (n) (u v : Fin m) :
      Walk R (n+b) u v ↔ ∃ z, Walk R n u z ∧ Walk R b z v := by
    induction n generalizing u with
    | zero => simp [Walk]
    | succ n ih =>
      rw [Nat.succ_add,Walk]
      simp only [ih, Walk]
      exact ⟨fun ⟨t,ht,z,hz,w⟩ => ⟨z,⟨t,ht,hz⟩,w⟩, fun ⟨z,⟨t,ht,hz⟩,w⟩ => ⟨t,ht,z,hz,w⟩⟩
  rw [path,path]
  exact exists_congr fun z => and_congr (da m E F hv x z) (db m E F hv z y)

lemma residue_determined {Ss : List (List ℕ)} {k j m c : ℕ} (pc : 0 < c)
    (cm : c ≤ m) (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m)
    (big : 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k)
    (phase : k ≡ j [MOD c]) (hd : Determines Ss j) : Determines Ss k := by
  by_contra hn
  obtain ⟨N,E,s,t,hv,ht,hf⟩ := finite_failure hn
  let R : Bool → SetRel (Fin N) (Fin N) := fun d => {z | E d z.1 z.2}
  have w (d : Bool) (n : ℕ) (x y : Fin N) :
      x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one, Walk]
      exact exists_congr fun z => and_congr_right fun _ => ih z
  exact residue_transfer pc cm one bd big phase hd R s t (fun S hS x y => by
    simp only [w]
    exact hv S hS x y) ((w _ _ _ _).mpr ht) (fun p => hf ((w _ _ _ _).mp p))

/- A divisor of c divides every determined length. From the polynomial
cutoff onward its multiples are exactly the determined lengths. -/
lemma eventual_divisor {Ss : List (List ℕ)} {m c : ℕ} (pc : 0 < c)
    (cm : c ≤ m) (one : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n = c)
    (bd : ∀ S ∈ Ss, ∀ s ∈ S, 1 ≤ s ∧ s ≤ m) :
    ∃ d : ℕ, 0 < d ∧ d ∣ c ∧ (∀ j, Determines Ss j → d ∣ j) ∧
      ∀ k, 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k → (Determines Ss k ↔ d ∣ k) := by
  classical
  let P := fun z : ℤ => ∃ n : ℕ, z ≡ n [ZMOD c] ∧ Determines Ss n
  have q0 : P 0 := ⟨0,by simp,fun _ _ _ _ _ _ => Iff.rfl⟩
  have per : Function.Periodic P c := by
    intro i
    have base := (Int.modEq_zero_iff_dvd.mpr (dvd_refl (c:ℤ))).add_left i
    rw [add_zero] at base
    exact propext ⟨fun ⟨n,h,hn⟩ => ⟨n,base.symm.trans h,hn⟩,
      fun ⟨n,h,hn⟩ => ⟨n,base.trans h,hn⟩⟩
  have has : ∃ u : ℕ, 0 < u ∧ Function.Periodic P u := ⟨c,pc,per⟩
  let d := Nat.find has
  have spec : 0 < d ∧ Function.Periodic P d := Nat.find_spec has
  have div (s : ℕ) (sp : Function.Periodic P s) : d ∣ s := by
    by_contra nd
    have nonzero : 0 < s%d := Nat.pos_of_ne_zero (fun eq => nd (Nat.dvd_of_mod_eq_zero eq))
    refine (Nat.mod_lt s spec.1).not_ge (Nat.find_min' has ⟨nonzero,?_⟩)
    intro x
    rw [Int.natCast_emod]
    have a := spec.2.int_mul ((s:ℤ)/d) (x+(s:ℤ)%d)
    rw [Int.cast_id,mul_comm,add_assoc,Int.emod_add_mul_ediv,sp x] at a
    exact a.symm
  have nec (j) (h : Determines Ss j) : d ∣ j := by
    apply div
    refine cyclic_back pc P per j ?_
    rintro z ⟨n,hn,w⟩
    refine ⟨n+j,?_,det_add w h⟩
    rw [Nat.cast_add]
    exact hn.add_right _
  refine ⟨d,spec.1,div _ per,nec,fun k big => ⟨nec _,?_⟩⟩
  intro h
  have hit : P k := by
    rw [← periodic_mod spec.2, ← Int.natCast_emod, Nat.mod_eq_zero_of_dvd h, Nat.cast_zero]
    exact q0
  obtain ⟨j,hj,hj'⟩ := hit
  exact residue_determined pc cm one bd big (Int.natCast_modEq_iff.mp hj) hj'

/- The polynomial subproblem is uniform in all the input data. -/
lemma pr_threshold {X : Type} [Primcodable X] {c m : X → ℕ}
    (hc : Primrec c) (hm : Primrec m) :
    Primrec fun x => 8*m x*((2*c x+1)*(32*c x*m x+2))+2*c x := by
  have mul := @Primrec.nat_mul
  have add := @Primrec.nat_add
  have inner := add.comp (mul.comp (mul.comp (Primrec.const 32) hc) hm) (Primrec.const 2)
  have mid := mul.comp (add.comp (mul.comp (Primrec.const 2) hc) (Primrec.const 1)) inner
  exact add.comp (mul.comp (mul.comp (Primrec.const 8) hm) mid) (mul.comp (Primrec.const 2) hc)

lemma pr_large :
    PrimrecPred fun x : List (List ℕ) × ℕ =>
      ∃ S ∈ x.1, ∃ c ∈ S, c < x.2 ∧ (∀ l ∈ S, l=c) ∧
        ∀ T ∈ x.1, (∀ l ∈ T, l < x.2) →
          ∀ m ∈ T, 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ x.2 := by
  apply prEx Primrec.fst
  apply prEx Primrec.fst
  refine (Primrec.nat_lt.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).and ?_
  apply PrimrecPred.and
  · apply prAll (Primrec.fst.comp Primrec.snd)
    exact Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  apply prAll (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec fun q : ℕ × List ℕ × ℕ × List ℕ × List (List ℕ) × ℕ => q.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  apply prImp
  · apply prAll Primrec.fst
    exact Primrec.nat_lt.comp Primrec.fst hk
  apply prAll Primrec.fst
  exact Primrec.nat_le.comp (pr_threshold (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst) hk

lemma pr_short_singleton :
    PrimrecPred fun x : List (List ℕ) × ℕ =>
      ∃ S ∈ x.1, ∃ c ∈ S, c < x.2 ∧ ∀ n ∈ S, n = c := by
  apply prEx Primrec.fst
  apply prEx Primrec.fst
  refine (Primrec.nat_lt.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).and ?_
  apply prAll (Primrec.fst.comp Primrec.snd)
  exact Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)

lemma pr_middle :
    PrimrecPred fun x : List (List ℕ) × ℕ =>
      ∃ S ∈ x.1, (∀ l ∈ S, l < x.2) ∧
      ∃ p ∈ S, (∃ a ∈ S, a ≠ p) ∧
      ∃ T ∈ x.1, (∀ l ∈ T, 2*p+l ≤ x.2) ∧ ∃ l ∈ T, 2 ≤ l := by
  apply prEx Primrec.fst
  apply PrimrecPred.and
  · apply prAll Primrec.fst
    exact Primrec.nat_lt.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  apply prEx Primrec.fst
  apply PrimrecPred.and
  · apply prEx (Primrec.fst.comp Primrec.snd)
    exact (Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).not
  apply prEx (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  apply PrimrecPred.and
  · apply prAll Primrec.fst
    exact Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  apply prEx Primrec.fst
  exact Primrec.nat_le.comp (Primrec.const _) Primrec.fst

lemma pr_pair_view (a b : ℕ) :
    PrimrecPred fun x : List (List ℕ) × ℕ =>
      ∃ S ∈ x.1, a ∈ S ∧ b ∈ S ∧ ∀ n ∈ S, n=a ∨ n=b := by
  apply prEx Primrec.fst
  refine (prMem (Primrec.const _) Primrec.fst).and ((prMem (Primrec.const _) Primrec.fst).and ?_)
  apply prAll Primrec.fst
  exact (Primrec.eq.comp Primrec.fst (Primrec.const _)).or
    (Primrec.eq.comp Primrec.fst (Primrec.const _))

lemma pr_square_cover :
    PrimrecPred fun x : List (List ℕ) × ℕ =>
      ∀ S ∈ x.1, (∀ l ∈ S, l < x.2) → ∀ s ∈ S, s%2=1 → 2*s+1 ≤ x.2 →
        ∃ t ∈ S, t%2=0 ∧ ∃ T ∈ x.1, s ∈ T ∧ t ∈ T ∧ ∀ l ∈ T, l=s ∨ l=t := by
  apply prAll Primrec.fst
  apply prImp
  · apply prAll Primrec.fst
    exact Primrec.nat_lt.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  apply prAll Primrec.fst
  refine prImp (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const _)) (Primrec.const _)) ?_
  refine prImp (Primrec.nat_le.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const _) Primrec.fst) (Primrec.const _))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) ?_
  apply prEx (Primrec.fst.comp Primrec.snd)
  refine (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const _)) (Primrec.const _)).and ?_
  apply prEx (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (prMem (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst).and
    ((prMem (Primrec.fst.comp Primrec.snd) Primrec.fst).and ?_)
  apply prAll Primrec.fst
  exact (Primrec.eq.comp Primrec.fst
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).or
    (Primrec.eq.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))

/- One algorithm covers the polynomial range, every target through
five, and a collection of short-target regimes. The condition on
the input is primitive recursive and uses list membership throughout. -/
set_option maxHeartbeats 1800000 in
lemma covered_decision :
    let good := fun (Ss : List (List ℕ)) (k : ℕ) =>
      k ≤ 5 ∨
      (¬ ∃ S ∈ Ss, ∃ c ∈ S, c < k ∧ ∀ n ∈ S, n = c) ∨
      (¬ ∃ S ∈ Ss, (∀ l ∈ S, l < k) ∧ ∃ p ∈ S, (∃ a ∈ S, a ≠ p) ∧
        ∃ T ∈ Ss, (∀ l ∈ T, 2*p+l ≤ k) ∧ ∃ l ∈ T, 2 ≤ l) ∨
      (∃ S ∈ Ss, ∃ c ∈ S, c < k ∧ (∀ l ∈ S, l=c) ∧
        ∀ T ∈ Ss, (∀ l ∈ T, l < k) → ∀ m ∈ T, 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k) ∨
      ((∃ S ∈ Ss, 1 ∈ S ∧ 2 ∈ S ∧ ∀ n ∈ S, n=1 ∨ n=2) ∧
       (∃ S ∈ Ss, 2 ∈ S ∧ 3 ∈ S ∧ ∀ n ∈ S, n=2 ∨ n=3)) ∨
      ((∃ S ∈ Ss, 2 ∈ S ∧ ∀ n ∈ S, n=2) ∧
       ((∃ S ∈ Ss, 1 ∈ S ∧ 3 ∈ S ∧ ∀ n ∈ S, n=1 ∨ n=3) ∨
         ∀ S ∈ Ss, (∀ l ∈ S, l < k) → ∀ s ∈ S, s%2=1 → 2*s+1 ≤ k →
          ∃ t ∈ S, t%2=0 ∧ ∃ T ∈ Ss, s ∈ T ∧ t ∈ T ∧ ∀ l ∈ T, l=s ∨ l=t))
    ∃ d : List (List ℕ) × ℕ → Bool, Computable d ∧
      ∀ (Ss : List (List ℕ)) (k : ℕ), (∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n) → 1 ≤ k →
        good Ss k → (d (Ss,k) = true ↔ Determines Ss k) := by
  classical
  intro good
  have pr2 : PrimrecPred fun x : List (List ℕ) × ℕ =>
      ∃ S ∈ x.1, 2 ∈ S ∧ ∀ n ∈ S, n = 2 := (pr_pair_view 2 2).of_eq fun _ => by simp
  have pg : PrimrecPred fun x : List (List ℕ) × ℕ => good x.1 x.2 :=
    (Primrec.nat_le.comp Primrec.snd (Primrec.const 5)).or (pr_short_singleton.not.or
      (pr_middle.not.or (pr_large.or (((pr_pair_view 1 2).and (pr_pair_view 2 3)).or
        (pr2.and ((pr_pair_view 1 3).or pr_square_cover))))))
  apply restricted_transfer _ pg
  intro all k pos hk easy separates h det
  obtain ⟨R,hv,ht,hf⟩ := h
  have ns : ∀ S ∈ all, k ∈ S → ∃ l ∈ S, l ≠ k := by
    intro S hS hs
    by_contra! hno
    obtain ⟨l,hl,hw⟩ := (hv S hS 0 1).1 ⟨k,hs,ht⟩
    rw [hno l hl] at hw
    exact hf hw
  let Ss := all.filter fun S => decide (∀ l ∈ S, l < k)
  have spec (S) : S ∈ Ss ↔ S ∈ all ∧ ∀ l ∈ S, l < k := by simp [Ss]
  have hd : Determines Ss k := by
    obtain ⟨small,sub,hd,slim⟩ := minimal_family pos hk ns det
    exact fun m E F h => hd m E F (fun S hS =>
      h S ((spec S).mpr ⟨sub hS,fun l hl => (slim _ hS _ hl).1⟩))
  have sub : Ss ⊆ all := fun S hS => ((spec S).mp hS).1
  have vv := fun S (hS : S ∈ Ss) => hv S (sub hS)
  have hp : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n := fun S hS => pos S (sub hS)
  have lt : ∀ S ∈ Ss, ∀ n ∈ S, n < k := fun S hS => ((spec S).mp hS).2
  have bd := fun S hS n hn => And.intro (hp S hS n hn) (lt S hS n hn)
  obtain ⟨six,noadj,sq⟩ := strict_limits bd hk hd R vv ht hf
  change good all k at easy
  rcases easy with low | nos | narrow | large | adj | both
  · omega
  · obtain ⟨S,hS,c,hc,_,one⟩ := needs_singleton hp hk hd
    exact nos ⟨S,sub hS,c,hc,lt _ hS _ hc,one⟩
  · obtain ⟨p,_,_,⟨S,hS,hp,hs⟩,U,hU,short,h⟩ := active_width
      (fun S hS n hn => ⟨hp S hS n hn,(lt S hS n hn).le⟩) hk hd R 0 1 vv ht hf
    exact narrow ⟨S,sub hS,lt S hS,p,hp,hs,U,sub hU,short,h⟩
  · obtain ⟨S,hS,c,hc,cl,one,large⟩ := large
    have hS' := (spec S).mpr ⟨hS,fun n hn => (one _ hn).symm ▸ cl⟩
    have mem (T) (hT : T ∈ Ss) (n) (hn : n ∈ T) : n ∈ Ss.flatten.toFinset :=
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨T,hT,hn⟩)
    obtain ⟨m,hm,top⟩ := Finset.exists_max_image _ id ⟨c,mem S hS' c hc⟩
    obtain ⟨U,hU,hu⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hm)
    exact polynomial_transfer (hp _ hS' _ hc) (top _ (mem S hS' _ hc)) ⟨S,hS',hc,one⟩
      (fun T hT n hn => ⟨hp _ hT _ hn,top _ (mem T hT _ hn)⟩)
      (large U (sub hU) (lt _ hU) _ hu) hd R 0 1 vv ht hf
  · apply noadj
    intro p hp hq
    obtain ⟨S,hS,hm,hn,only⟩ : ∃ S ∈ all, p ∈ S ∧ p+1 ∈ S ∧ ∀ n ∈ S, n=p ∨ n=p+1 := by
      rcases show p = 1 ∨ p = 2 by omega with rfl | rfl
      · exact adj.1
      · exact adj.2
    exact ⟨S,(spec S).mpr ⟨hS,fun n hn => by have := only n hn; omega⟩,hm,hn,only⟩
  · obtain ⟨⟨S,hS,hs,one⟩,other⟩ := both
    have miss := sq ⟨S,(spec S).mpr ⟨hS,fun n hn => by have := one n hn; omega⟩,
      hs,one⟩
    rcases other with ⟨U,hU,u,v,all'⟩ | cov
    · exact miss.2.2 ⟨U,(spec U).mpr ⟨hU,fun n hn => by have := all' n hn; omega⟩,u,v,all'⟩
    apply miss.2.1
    intro U hU s hs hodd hle
    obtain ⟨t,ht,he,W,hW,u,v,only⟩ := cov _ (sub hU) (lt _ hU) _ hs hodd hle
    have := lt _ hU _ hs
    have := lt _ hU _ ht
    exact ⟨t,ht,he,W,(spec W).mpr ⟨hW,fun n hn => by have := only n hn; omega⟩,
      s,u,t,v,only,0,rfl,rfl,rfl⟩

lemma rec_max_length :
    let M := fun Ss : List (List ℕ) => Ss.flatten.foldr max 0
    Primrec M ∧ ∀ Ss, ∀ S ∈ Ss, ∀ l ∈ S, l ≤ M Ss := by
  intro M
  constructor
  · have step : Primrec₂ fun (_ : List (List ℕ)) (q : ℕ × ℕ) => max q.1 q.2 :=
      Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_foldr Primrec.list_flatten (Primrec.const 0) step
  intro Ss S hS l hl
  have mem := List.mem_flatten.mpr (show ∃ t ∈ Ss, l ∈ t from ⟨S,hS,hl⟩)
  unfold M
  revert mem
  induction Ss.flatten with
  | nil => simp
  | cons a t ih =>
    intro mem
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

lemma gap_value {N M a : ℕ} (ha : 0 < a) (le : a ≤ M)
    (d : ℕ → Bool) (gap : ℕ → ℕ)
    (where' : ∀ n, N < n → (d n = true ↔ a ∣ n))
    (hg : ∀ n, 1 ≤ gap n ∧ (M < gap n ∨ d (n+gap n) = true) ∧
        ∀ t, 1 ≤ t → (M < t ∨ d (n+t) = true) → gap n ≤ t) :
    gap (N+gap N) % (M+1) = a := by
  have next (n) (h : N ≤ n) (t : ℕ) (pt : 1 ≤ t) (lt : t ≤ a) (dv : a ∣ n+t) :
      gap n ≤ a ∧ a ∣ n+gap n := by
    have u := (hg n).2.2 t pt (Or.inr ((where' _ (by omega)).mpr dv))
    have := (hg n).1
    exact ⟨u.trans lt,(where' _ (by omega)).mp ((hg n).2.1.resolve_left (by omega))⟩
  have hm := Nat.mod_lt N ha
  obtain ⟨_,h⟩ := next N le_rfl (a-N%a) (by omega) (by omega)
    (show a ∣ N+(a-N%a) from ⟨N/a+1, by rw [Nat.mul_succ]; have := Nat.mod_add_div N a; omega⟩)
  let n := N+gap N
  obtain ⟨b,w⟩ := next n (Nat.le_add_right _ _) a ha le_rfl (dvd_add h (dvd_refl _))
  have q : a ≤ gap n := Nat.le_of_dvd (hg n).1 ((Nat.dvd_add_right h).mp w)
  change gap n % (M+1) = a
  rw [le_antisymm b q,Nat.mod_eq_of_lt (by omega)]


/- A two-sheeted chain. At the prescribed displacement the sheet
must match. Strict displacements on one chosen side are free. -/
set_option maxHeartbeats 1000000 in
lemma slope_powers (k : ℕ) (early : Bool) (q : ℕ → Bool) :
    let X := Fin (k+1) × Bool
    let tag := fun x : X => q x.1.val ^^ x.2
    ∃ R : SetRel X X, ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      x ∈ R.preimage^[n] {y} ↔
        (x.1.val+n = y.1.val ∧ tag x = tag y) ∨
        if early then x.1.val+n < y.1.val else y.1.val < x.1.val+n := by
  intro X tag
  let P := fun (n : ℕ) (x y : X) =>
    (x.1.val+n = y.1.val ∧ tag x = tag y) ∨
      if early then x.1.val+n < y.1.val else y.1.val < x.1.val+n
  let R : SetRel X X := {e | P 1 e.1 e.2}
  refine ⟨R,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    intro x y
    simp only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,
      exists_eq_left]
    rfl
  | succ n hn ih =>
    intro x y
    rw [unroll_one]
    constructor
    · rintro ⟨z,hx,hy⟩
      change P 1 x z at hx
      have h := (ih z y).mp hy
      unfold P at hx
      cases early <;> simp only [if_true,Bool.false_eq_true,if_false] at hx h ⊢ <;>
        rcases hx with ⟨a,b⟩|u <;> rcases h with ⟨c,d⟩|v
      all_goals first | (left; exact ⟨by omega,b.trans d⟩) | (right; omega)
    · intro h
      by_cases low : x.1.val < k
      · let i : Fin (k+1) := ⟨x.1.val+1,by omega⟩
        let z : X := (i, q i.val ^^ tag x)
        have ez : tag z = tag x := by
          change (q i.val ^^ (q i.val ^^ tag x)) = tag x
          cases q i.val <;> cases tag x <;> rfl
        have zi : z.1.val = x.1.val+1 := rfl
        refine ⟨z,Or.inl ⟨rfl,ez.symm⟩,(ih _ _).mpr ?_⟩
        rw [ez,zi,show x.1.val+1+n=x.1.val+n.succ by omega]
        exact h
      · cases early <;> simp only [if_true,if_false,Bool.false_eq_true] at h
        · refine ⟨x,Or.inr (show x.1.val < x.1.val+1 by omega),(ih _ _).mpr (Or.inr ?_)⟩
          change y.1.val < x.1.val+n
          omega
        · omega


lemma slope_failure {Ss : List (List ℕ)} {k : ℕ} (hk : 1 ≤ k)
    (hp : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n)
    (miss : ¬ (∀ early : Bool, ∀ a : ℕ, 0 < a → (∀ S ∈ Ss, ∀ s ∈ S,
      (∀ t ∈ S, if early then s ≤ t else t ≤ s) → a ∣ s) → a ∣ k)) :
    ∃ (Y : Type) (_ : Finite Y), Nat.card Y ≤ 2*(k+1) ∧
      ∃ (U V : SetRel Y Y) (x y : Y),
        (∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ U.preimage^[n] {b}) ↔
          (∃ n ∈ S, a ∈ V.preimage^[n] {b})) ∧
        x ∈ U.preimage^[k] {y} ∧ x ∉ V.preimage^[k] {y} := by
  classical
  push Not at miss
  obtain ⟨early,a,_,ext,nd⟩ := miss
  let X := Fin (k+1) × Bool
  let q := fun n : ℕ => decide (a ∣ n)
  let shift := fun d n => if d=true then false else q n
  choose R run using fun d : Bool => slope_powers k early (shift d)
  let tag := fun (d : Bool) (x : X) => shift d x.1.val ^^ x.2
  have pass (S) (hS : S ∈ Ss) (d e) (x y : X)
      (h : ∃ n ∈ S, x ∈ (R d).preimage^[n] {y}) :
      ∃ n ∈ S, x ∈ (R e).preimage^[n] {y} := by
    obtain ⟨n,hn,w⟩ := h
    rcases (run d n (hp _ hS _ hn) x y).mp w with ⟨eq,match'⟩ | alt
    · by_cases good : ∀ t ∈ S, if early then n ≤ t else t ≤ n
      · have dv := ext S hS n hn good
        have qq : q y.1.val = q x.1.val := by rw [← eq]; simp [q,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv]
        refine ⟨n,hn,(run e n (hp _ hS _ hn) x y).mpr (Or.inl ⟨eq,?_⟩)⟩
        change tag d x = tag d y at match'
        change tag e x = tag e y
        cases d <;> cases e <;> simp [tag,shift,qq] at match' ⊢ <;> assumption
      push Not at good
      obtain ⟨r,hr,h⟩ := good
      refine ⟨r,hr,(run e r (hp _ hS _ hr) x y).mpr (Or.inr ?_)⟩
      cases early <;> simp only [if_true,Bool.false_eq_true,if_false] at h ⊢ <;> omega
    · exact ⟨n,hn,(run e n (hp _ hS _ hn) x y).mpr (Or.inr alt)⟩
  let s : X := (⟨0,by omega⟩,false)
  let t : X := (⟨k,by omega⟩,false)
  refine ⟨X,inferInstance,?_,R true,R false,s,t,
    fun S hS x y => ⟨pass S hS true false x y,pass S hS false true x y⟩,
    (run true k hk s t).mpr (Or.inl ⟨by simp [s,t],rfl⟩),?_⟩
  · simp [X,Nat.card_eq_fintype_card,mul_comm]
  · rw [run false k hk]
    simp [s,t,shift,q,nd]


/- A single source and a chain with one initial loop. The source
can reach vertex j at every positive time in the first graph and
at every positive time other than j in the second. -/
set_option maxHeartbeats 1200000 in
lemma single_chain {Ss : List (List ℕ)} {k : ℕ} (hk : 1 ≤ k)
    (hp : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n)
    (miss : ¬ ∃ S ∈ Ss, ∃ n ∈ S, n ≤ k ∧ ∀ l ∈ S, l=n) :
    ∃ (Y : Type) (_ : Finite Y), Nat.card Y ≤ k+2 ∧
      ∃ (U V : SetRel Y Y) (x y : Y),
        (∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ U.preimage^[n] {b}) ↔
          (∃ n ∈ S, a ∈ V.preimage^[n] {b})) ∧
        x ∈ U.preimage^[k] {y} ∧ x ∉ V.preimage^[k] {y} := by
  let X := Option (Fin (k+1))
  let A := fun (d : Bool) (x y : X) => match x,y with
    | _,none => False
    | none,some j => d=true ∨ j.val ≠ 1
    | some i,some j => i.val = j.val-1
  let R : Bool → SetRel X X := fun d => {z | A d z.1 z.2}
  have old (n : ℕ) (i : Fin (k+1)) (y : X) :
      some i ∈ (R true).preimage^[n] {y} ↔ some i ∈ (R false).preimage^[n] {y} := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one,unroll_one]
      apply exists_congr
      rintro (_|j)
      · exact iff_of_false (fun h => h.1) (fun h => h.1)
      exact and_congr Iff.rfl (ih j)
  have run (d) (n : ℕ) (hn : 1 ≤ n) (j : Fin (k+1)) :
      none ∈ (R d).preimage^[n] {some j} ↔ d=true ∨ j.val ≠ n := by
    induction n,hn using Nat.le_induction generalizing j with
    | base =>
      simp only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,exists_eq_left]
      rfl
    | succ n hn ih =>
      rw [pre_plus]
      simp only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,exists_eq_left]
      constructor
      · rintro ⟨_|i,h,a⟩
        · have empty (r : ℕ) (pr : 1 ≤ r) :
              none ∉ (R d).preimage^[r] {none} := by
            cases r with
            | zero => omega
            | succ r =>
              rw [pre_plus]
              simp only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,exists_eq_left]
              rintro ⟨x,_,e⟩
              cases x <;> exact e
          exact (empty n hn h).elim
        change i.val = j.val-1 at a
        exact ((ih i).mp h).imp_right (by omega)
      · intro h
        let i : Fin (k+1) := ⟨j.val-1,by omega⟩
        exact ⟨some i,(ih i).mpr (h.imp_right (by dsimp [i]; omega)),rfl⟩
  let t : Fin (k+1) := ⟨k,by omega⟩
  refine ⟨X,inferInstance,?_,R true,R false,none,some t,?_,
    (run true k hk t).mpr (Or.inl rfl),fun h => ?_⟩
  · simp [X,Nat.card_eq_fintype_card]
  · intro S hs x y
    cases x with
    | some i => exact exists_congr fun n => and_congr_right fun _ => old n i y
    | none =>
      cases y with
      | none =>
        apply exists_congr
        intro n
        apply and_congr_right
        intro hn
        have pos := hp S hs n hn
        cases n with
        | zero => omega
        | succ n =>
          rw [pre_plus,pre_plus]
          simp only [Function.iterate_one,SetRel.mem_preimage,Set.mem_singleton_iff,exists_eq_left]
          constructor <;> rintro ⟨x,_,e⟩ <;> cases x <;> exact False.elim e
      | some j =>
        constructor
        · rintro ⟨n,hn,_⟩
          by_contra! bad
          have all (l) (hl : l ∈ S) : l=j.val := by
            by_contra ne
            exact bad l hl ((run false l (hp _ hs _ hl) j).mpr (Or.inr (Ne.symm ne)))
          exact miss ⟨S,hs,n,hn,by have := all n hn; omega,
            fun l hl => (all l hl).trans (all n hn).symm⟩
        · rintro ⟨n,hn,_⟩
          exact ⟨n,hn,(run true n (hp _ hs _ hn) j).mpr (Or.inl rfl)⟩
  exact ((run false k hk t).mp h).elim (by simp) (fun f => f rfl)


/- A linear bound in the query length on the number of vertices
needed to refute determinacy above the polynomial cutoff. -/
lemma small_witness {Ss : List (List ℕ)} {k : ℕ} (hk : 1 ≤ k)
    (hp : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n)
    (scope : (¬ ∃ S ∈ Ss, ∃ n ∈ S, n ≤ k ∧ ∀ l ∈ S, l=n) ∨
      ∃ c m : ℕ, (∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n=c) ∧
        (∀ S ∈ Ss, ∀ n ∈ S, n ≤ m) ∧ 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k)
    (fail : ¬ Determines Ss k) :
    ∃ (Y : Type) (_ : Finite Y), Nat.card Y ≤ 2*(k+1) ∧
      ∃ (U V : SetRel Y Y) (x y : Y),
        (∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ U.preimage^[n] {b}) ↔
          (∃ n ∈ S, a ∈ V.preimage^[n] {b})) ∧
        x ∈ U.preimage^[k] {y} ∧ x ∉ V.preimage^[k] {y} := by
  rcases scope with miss | ⟨c,m,hc,up,big⟩
  · obtain ⟨Y,f,le,h⟩ := single_chain hk hp miss
    exact ⟨Y,f,by omega,h⟩
  have pc : 0<c := by obtain ⟨S,hS,h,_⟩ := hc; exact hp _ hS _ h
  have cm : c ≤ m := by obtain ⟨S,hS,h,_⟩ := hc; exact up _ hS _ h
  by_contra hn
  refine fail ((circle_iff pc cm hc (fun S hS n hl => ⟨hp _ hS _ hl,up _ hS _ hl⟩)
    big).mpr ⟨?_,?_⟩)
  · intro e a pa dv
    by_contra nd
    refine hn (slope_failure hk hp (fun H => nd (H e a pa dv)))
  intro Y f cap U V _ agree x y w
  by_contra no
  have fit : c*m ≤ k := by
    have im : c ≤ (2*c+1)*(32*c*m+2) :=
      le_trans (by omega : c ≤ 2*c+1) (Nat.le_mul_of_pos_right _ (by omega))
    have h := Nat.mul_le_mul_left m im
    rw [mul_comm m c] at h
    rw [mul_assoc 8] at big
    omega
  exact hn ⟨Y,f,by rw [mul_assoc] at cap; omega,U,V,x,y,agree,w,no⟩


lemma numbered_failure {Ss : List (List ℕ)} {k : ℕ} {B : ℕ} 
    (h : ∃ (Y : Type) (_ : Finite Y), Nat.card Y ≤ B ∧
      ∃ (U V : SetRel Y Y) (x y : Y),
        (∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ U.preimage^[n] {b}) ↔
          (∃ n ∈ S, a ∈ V.preimage^[n] {b})) ∧
        x ∈ U.preimage^[k] {y} ∧ x ∉ V.preimage^[k] {y}) :
    ∃ m, m ≤ B ∧ ∃ E : Bool → Fin m → Fin m → Prop, ∃ s t,
      (∀ S ∈ Ss, ∀ x y, query (E true) S x y ↔ query (E false) S x y) ∧
      Walk (E true) k s t ∧ ¬ Walk (E false) k s t := by
  obtain ⟨X,f,card,A,C,s,t,view,yes,no⟩ := h
  let e := Finite.equivFin X
  let G := fun (R : SetRel X X) (i j : Fin (Nat.card X)) => (e.symm i,e.symm j) ∈ R
  have w (R : SetRel X X) (l : ℕ) (u v : X) :
      Walk (G R) l (e u) (e v) ↔ u ∈ R.preimage^[l] {v} := by
    induction l generalizing u with
    | zero => simp [Walk]
    | succ l ih =>
      rw [Walk, unroll_one, ← e.exists_congr_right]
      simp [G, ih]
  refine ⟨Nat.card X,card,(fun d => if d then G A else G C),e s,e t,?_,
    (w A k s t).mpr yes,fun q => no ((w C k s t).mp q)⟩
  intro S hS i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change query (G A) S (e i) (e j) ↔ query (G C) S (e i) (e j)
  simp only [query,w]
  exact view _ hS i j

lemma graph_test :
    ∃ T : (List (List ℕ) × ℕ) × ℕ → Prop, PrimrecPred T ∧
      ∀ Ss k n, (∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) → 1 ≤ k →
      2 ≤ n → k < n → (∀ S ∈ Ss, ∀ l ∈ S, l < n) →
      (T ((Ss,k),n) → ¬ Determines Ss k) ∧
      ∀ B, B+2 ≤ n → (∃ (Y : Type) (_ : Finite Y), Nat.card Y ≤ B ∧
      ∃ (U V : SetRel Y Y) (x y : Y),
        (∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ U.preimage^[n] {b}) ↔
          (∃ n ∈ S, a ∈ V.preimage^[n] {b})) ∧
        x ∈ U.preimage^[k] {y} ∧ x ∉ V.preimage^[k] {y}) → T ((Ss,k),n) := by
  let idx := fun (d : Bool) (x y a : ℕ) => Nat.pair x (Nat.pair y (Nat.pair a (if d then 1 else 0))) + 2
  let trial := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ)
      (P : Bool → ℕ → ℕ → ℕ → Prop) =>
    P true k 0 1 ∧ ¬ P false k 0 1 ∧
    (∀ i ∈ List.range n, ∀ j ∈ List.range n, ∀ S ∈ Ss,
      (∃ l ∈ S, P true l i j) ↔ ∃ l ∈ S, P false l i j) ∧
    (∀ d ∈ [true, false], ∀ i ∈ List.range n, ∀ j ∈ List.range n,
      ∀ a ∈ List.range n, a+2 < n →
      (∀ z ∈ List.range n, P d 1 i z → P d (a+1) z j → P d (a+2) i j) ∧
      (P d (a+2) i j →
        (big = true → idx d i j a < n →
          P d 1 i (idx d i j a) ∧ P d (a+1) (idx d i j a) j) ∧
        (big = false → ∃ z ∈ List.range n, P d 1 i z ∧ P d (a+1) z j)))
  let table := fun n : ℕ =>
    ([true, false] ×ˢ (List.range n ×ˢ (List.range n ×ˢ List.range n))).sublists
  let test := fun (big : Bool) (Ss : List (List ℕ)) (k n : ℕ) =>
    ∃ p ∈ table n, trial big Ss k n (fun d l i j => (d,l,i,j) ∈ p)
  let fits := fun (Ss : List (List ℕ)) (k n : ℕ) =>
    2 ≤ n ∧ k < n ∧ ∀ S ∈ Ss, ∀ l ∈ S, l < n

  have ht : PrimrecPred (fun x : (List (List ℕ) × ℕ) × ℕ =>
      test false x.1.1 x.1.2 x.2) := prTest false
  refine ⟨_,ht,?_⟩
  intro Ss k n hp hk h1 h2 h3
  have fit : fits Ss k n := ⟨h1,h2,h3⟩
  refine ⟨realize_finite hp hk fit,?_⟩
  intro B le h
  obtain ⟨m,hm,E,s,t,agree,good,bad⟩ := numbered_failure h
  exact produce_table E s t agree good bad false fit (fun _ => (Nat.add_le_add_right hm 2).trans le)


/- A single primitive recursive predicate suffices for every
instance with a counterexample within a specified bound. -/
set_option maxHeartbeats 450000 in
lemma bounded_search :
    ∃ d : (List (List ℕ) × ℕ) × ℕ → Bool, Primrec d ∧
      ∀ Ss k B, (∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) → 1 ≤ k →
        (¬ Determines Ss k → ∃ (Y : Type) (_ : Finite Y), Nat.card Y ≤ B ∧
      ∃ (U V : SetRel Y Y) (x y : Y),
        (∀ S ∈ Ss, ∀ a b, (∃ n ∈ S, a ∈ U.preimage^[n] {b}) ↔
          (∃ n ∈ S, a ∈ V.preimage^[n] {b})) ∧
        x ∈ U.preimage^[k] {y} ∧ x ∉ V.preimage^[k] {y}) →
        (d ((Ss,k),B) = true ↔ Determines Ss k) := by
  classical
  obtain ⟨T,pr,h⟩ := graph_test
  let M := fun Ss : List (List ℕ) => Ss.flatten.foldr max 0
  obtain ⟨recM,maxM⟩ := rec_max_length
  let N := fun x : (List (List ℕ) × ℕ) × ℕ => x.2+2+x.1.2+M x.1.1
  have rn : Primrec N := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))
      (Primrec.snd.comp Primrec.fst)) (recM.comp (Primrec.fst.comp Primrec.fst))
  have p : PrimrecPred fun x : (List (List ℕ) × ℕ) × ℕ =>
      ¬ T (x.1,N x) := pr.not.comp (Primrec.fst.pair rn)
  have bool (a : (List (List ℕ) × ℕ) × ℕ → Prop) (ha : PrimrecPred a) :
      ∃ d : (List (List ℕ) × ℕ) × ℕ → Bool, Primrec d ∧ ∀ x, d x = true ↔ a x :=
    ⟨_,ha.decide,fun _ => decide_eq_true_iff⟩
  obtain ⟨d,hd,ok⟩ := bool _ p
  refine ⟨d,hd,?_⟩
  intro Ss k B hp hk bound
  let n := N ((Ss,k),B)
  have high : B+2 ≤ n ∧ k < n ∧ M Ss < n := by
    change B+2 ≤ B+2+k+M Ss ∧ k < B+2+k+M Ss ∧ M Ss < B+2+k+M Ss
    omega
  obtain ⟨no,yes⟩ := h Ss k n hp hk (by omega) high.2.1
    (fun S hS l hl => (maxM _ _ hS _ hl).trans_lt high.2.2)
  rw [ok]
  exact ⟨fun hg => Classical.byContradiction fun hn => hg (yes B high.1 (bound hn)), fun hd t => no t hd⟩

lemma large_search :
    ∃ d : List (List ℕ) × ℕ → Bool, Primrec d ∧
      ∀ Ss k, (∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n) → 1 ≤ k →
      ((¬ ∃ S ∈ Ss, ∃ n ∈ S, n ≤ k ∧ ∀ l ∈ S, l=n) ∨
      ∃ c m : ℕ, (∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n=c) ∧
        (∀ S ∈ Ss, ∀ n ∈ S, n ≤ m) ∧ 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k) →
      (d (Ss,k) = true ↔ Determines Ss k) := by
  obtain ⟨d,hd,h⟩ := bounded_search
  exact ⟨_,hd.comp (Primrec.id.pair (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))),
    fun Ss k hp hk good => h _ _ _ hp hk (small_witness hk hp good)⟩


lemma pr_gap (M : List (List ℕ) → ℕ) (hm : Primrec M)
    (d : List (List ℕ) × ℕ → Bool) (hd : Primrec d) :
    ∃ gap : List (List ℕ) × ℕ → ℕ, Primrec gap ∧
      ∀ Ss n, 1 ≤ gap (Ss,n) ∧ (M Ss < gap (Ss,n) ∨ d (Ss,n+gap (Ss,n)) = true) ∧
        ∀ t, 1 ≤ t → (M Ss < t ∨ d (Ss,n+t) = true) → gap (Ss,n) ≤ t := by
  let P := fun (x : List (List ℕ) × ℕ) (n : ℕ) => M x.1 ≤ n ∨ d (x.1,x.2+(n+1)) = true
  have ex (x) : ∃ n, P x n := ⟨_,Or.inl le_rfl⟩
  have arg : Primrec fun p : (List (List ℕ) × ℕ) × ℕ => (p.1.1,p.1.2+(p.2+1)) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
  have cond : PrimrecPred fun p : (List (List ℕ) × ℕ) × ℕ => M p.1.1 ≤ p.2 :=
    Primrec.nat_le.comp (hm.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have cp : PrimrecPred fun p : (List (List ℕ) × ℕ) × ℕ => P p.1 p.2 :=
    cond.or (Primrec.eq.comp (hd.comp arg) (Primrec.const true))
  classical
  have cg : Primrec fun x => Nat.find (ex x) := by
    refine Primrec.of_graph ⟨_,hm.comp Primrec.fst,fun x => Nat.find_min' (ex x)
      (Or.inl (le_refl (M x.1)))⟩ ?_
    have small : PrimrecPred fun p : (List (List ℕ) × ℕ) × ℕ =>
        ∀ n ∈ List.range p.2, ¬ P p.1 n :=
      prAll (Primrec.list_range.comp Primrec.snd)
        (cp.not.comp ((Primrec.fst.comp Primrec.snd).pair Primrec.fst))
    refine (cp.and small).of_eq ?_
    rintro ⟨x,n⟩
    change (P x n ∧ ∀ i ∈ List.range n, ¬ P x i) ↔ Nat.find (ex x) = n
    constructor
    · rintro ⟨pn,no⟩
      exact le_antisymm (Nat.find_min' _ pn) (le_of_not_gt fun lt =>
        no _ (List.mem_range.mpr lt) (Nat.find_spec (ex x)))
    · rintro rfl
      exact ⟨Nat.find_spec _, fun _ h => Nat.find_min _ (List.mem_range.mp h)⟩
  refine ⟨fun x => Nat.find (ex x)+1, Primrec.nat_add.comp cg (Primrec.const 1),?_⟩
  intro Ss n
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · rcases Nat.find_spec (ex (Ss,n)) with h | h
    · exact Or.inl (Nat.lt_succ_of_le h)
    · exact Or.inr h
  · rintro (_|t) ht h
    · omega
    exact Nat.succ_le_succ (Nat.find_min' (ex _) (h.imp_left Nat.le_of_lt_succ))


/- Compute the eventual divisor with the views as the only input.
Zero is the answer when no positive length is determined. The two
searches probe at most twice the maximum view length plus two
successive positions above the uniform threshold. -/
set_option maxHeartbeats 1800000 in
lemma primrec_divisor :
    ∃ D : List (List ℕ) → ℕ, Primrec D ∧
      ∀ Ss, (∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n) →
        (D Ss = 0 ↔ ¬ ∃ S ∈ Ss, ∃ c ∈ S, ∀ n ∈ S, n=c) ∧
        (∀ j, Determines Ss j → D Ss ∣ j) ∧
        ∀ c m, (∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n=c) → (∀ S ∈ Ss, ∀ n ∈ S, n ≤ m) →
        ∀ k, 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k → (Determines Ss k ↔ D Ss ∣ k) := by
  classical
  let M := fun Ss : List (List ℕ) => Ss.flatten.foldr max 0
  obtain ⟨recM,maxM⟩ := rec_max_length
  let N := fun Ss => 8*M Ss*((2*M Ss+1)*(32*M Ss*M Ss+2))+2*M Ss
  have recN : Primrec N := pr_threshold recM recM
  obtain ⟨d,hd,dec⟩ := large_search
  obtain ⟨gap,cg,hg⟩ := pr_gap M recM d hd
  let D := fun Ss => gap (Ss,N Ss+gap (Ss,N Ss)) % (M Ss+1)
  have recD : Primrec D :=
    Primrec.nat_mod.comp
      (cg.comp (Primrec.id.pair (Primrec.nat_add.comp recN
        (cg.comp (Primrec.id.pair recN)))))
      (Primrec.nat_add.comp recM (Primrec.const 1))
  refine ⟨D,recD,?_⟩
  intro Ss hp
  have core (c m) (sing : ∃ S ∈ Ss, c ∈ S ∧ ∀ n ∈ S, n=c)
      (bd : ∀ S ∈ Ss, ∀ n ∈ S, n ≤ m) :
      0 < D Ss ∧ (∀ j, Determines Ss j → D Ss ∣ j) ∧
        ∀ k, 8*m*((2*c+1)*(32*c*m+2))+2*c ≤ k → (Determines Ss k ↔ D Ss ∣ k) := by
    obtain ⟨S,hS,hc,only⟩ := sing
    have pc := hp S hS c hc
    have cm : c ≤ M Ss := maxM Ss S hS c hc
    have Mbound := fun U hU n hn => And.intro (hp U hU n hn) (maxM Ss U hU n hn)
    have sing' : ∃ T ∈ Ss, c ∈ T ∧ ∀ n ∈ T, n=c := ⟨S,hS,hc,only⟩
    obtain ⟨a,pa,ac,div,ok⟩ := eventual_divisor pc cm sing' Mbound
    have ca : a ≤ M Ss := (Nat.le_of_dvd pc ac).trans cm
    have eq : D Ss = a := by
      apply gap_value (N := N Ss) pa ca (fun n => d (Ss,n)) (fun n => gap (Ss,n)) _ (hg Ss)
      intro n hn
      have big : 8*M Ss*((2*c+1)*(32*c*M Ss+2))+2*c ≤ n := by
        apply le_trans _ hn.le
        unfold N
        gcongr
      have pn : 1 ≤ n := by omega
      exact (dec Ss n hp pn (Or.inr ⟨c,M Ss,sing',maxM Ss,big⟩)).trans (ok n big)
    have upper : M Ss ≤ m := by
      have all (t : List ℕ) (h : ∀ l ∈ t, l ≤ m) : t.foldr max 0 ≤ m := by
        induction t with
        | nil => exact Nat.zero_le _
        | cons b t ih =>
          exact max_le (h b List.mem_cons_self) (ih fun l hl => h l (List.mem_cons_of_mem _ hl))
      apply all
      intro l hl
      obtain ⟨U,hU,hu⟩ := List.mem_flatten.mp hl
      exact bd _ hU _ hu
    rw [eq]
    refine ⟨pa,div,fun k big => ok k (le_trans ?_ big)⟩
    gcongr
  have absent (no : ¬ ∃ S ∈ Ss, ∃ c ∈ S, ∀ n ∈ S, n=c) : D Ss = 0 := by
    have fail (n : ℕ) : gap (Ss,n) = M Ss+1 := by
      obtain ⟨pos,choice,small⟩ := hg Ss n
      have le := small (M Ss+1) (Nat.succ_pos _) (Or.inl (by omega))
      rcases choice with h | hit
      · omega
      have none : ¬ ∃ S ∈ Ss, ∃ c ∈ S, c ≤ n+gap (Ss,n) ∧ ∀ r ∈ S, r=c :=
        fun ⟨S,hS,c,hc,_,one⟩ => no ⟨S,hS,c,hc,one⟩
      have hd' := (dec Ss _ hp (by omega : 1 ≤ n+gap (Ss,n)) (Or.inl none)).mp hit
      obtain ⟨S,hS,c,hc,_,one⟩ := needs_singleton hp (by omega) hd'
      exact (no ⟨S,hS,c,hc,one⟩).elim
    unfold D
    rw [fail, Nat.mod_self]
  refine ⟨⟨?_,absent⟩,?_,fun c m h b => (core c m h b).2.2⟩
  · rintro he ⟨S,hS,c,hc,one⟩
    exact (core c (M Ss) ⟨S,hS,hc,one⟩ (maxM Ss)).1.ne' he
  · intro j h
    by_cases hj : j = 0
    · rw [hj]
      exact dvd_zero _
    obtain ⟨S,hS,c,hc,_,one⟩ := needs_singleton hp (by omega) h
    exact (core c (M Ss) ⟨S,hS,hc,one⟩ (maxM Ss)).2.1 j h


/- Two rotations with a shared clock. A view match may pay for
a change of phase on the clock. The prices must add, and a
nonempty collection of changes returning to zero must cost more
than the target length. -/
set_option maxHeartbeats 1200000 in
lemma rotation_negative {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l)
    {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (a : Bool → G) (b : H)
    (ne : k • a true ≠ k • a false)
    (fee : ℕ → H → Prop)
    (price : ¬ fee k 0)
    (mono : ∀ n m z, n ≤ m → fee n z → fee m z)
    (add : ∀ n m x y, fee n x → fee m y → fee (n+m) (x+y))
    (cover : ∀ d e, ∀ S ∈ Ss, ∀ n ∈ S, ∃ r ∈ S,
      (n • a d = r • a e ∧ n • b = r • b) ∨ fee r (n • b - r • b)) :
    ¬ Determines Ss k := by
  let X := G × H
  let P : SetRel X X := {z | z.1.2=z.2.2}
  let A : Bool → SetRel X X := fun d => {z | z.2=(z.1.1+a d,z.1.2+b)}
  let T : ℕ → SetRel X X := fun r => {z | fee r (z.2.2-z.1.2-r • b)}
  let p := fun (n : ℕ) (x : X) => x=(n • a false,n • b) ∨ fee n (x.2-n • b)
  have w (d : Bool) (n : ℕ) (x y : X) : x ∈ (A d).preimage^[n] {y} ↔
      y=(x.1+n • a d,x.2+n • b) := by
    induction n generalizing x with
    | zero => simp [eq_comm]
    | succ n ih =>
      rw [unroll_one]
      change (∃ z, z=(x.1+a d,x.2+b) ∧ z ∈ (A d).preimage^[n] {y}) ↔ _
      rw [exists_eq_left,ih]
      simp only [succ_nsmul,add_assoc,add_comm (a d) (n • a d),add_comm b (n • b)]
  refine weighted_alt hp P A T (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ (0 : X)
    (k • a true,k • b) ((w _ _ _ _).mpr (by simp)) p (Or.inl (by simp; rfl)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨z,p₁,p₂⟩ := SetRel.mem_comp.mp h
    exact Eq.trans (show x.2=z.2 from p₁) p₂
  · rintro r ⟨x,y⟩ h
    obtain ⟨z,p₁,p₂⟩ := SetRel.mem_comp.mp h
    change x.2=z.2 at p₁
    change fee r (y.2-x.2-r • b)
    rw [p₁]
    exact p₂
  · rintro r ⟨x,y⟩ h
    obtain ⟨z,p₁,p₂⟩ := SetRel.mem_comp.mp h
    change z.2=y.2 at p₂
    change fee r (y.2-x.2-r • b)
    rw [← p₂]
    exact p₁
  · rintro d e ⟨x,y⟩ h
    obtain ⟨z,p₁,p₂⟩ := SetRel.mem_comp.mp h
    change x.2=z.2 at p₁
    change y=(z.1+a d,z.2+b) at p₂
    refine SetRel.mem_comp.mpr ⟨(x.1+a e,x.2+b),rfl,?_⟩
    change x.2+b=y.2
    rw [p₂,p₁]
  · rintro d e ⟨x,y⟩ h
    obtain ⟨z,p₁,p₂⟩ := SetRel.mem_comp.mp h
    change z=(x.1+a d,x.2+b) at p₁
    change z.2=y.2 at p₂
    subst z
    refine SetRel.mem_comp.mpr ⟨(y.1-a e,x.2),rfl,?_⟩
    change y=(y.1-a e+a e,x.2+b)
    rw [sub_add_cancel,show x.2+b=y.2 from p₂]
  · intro d e S hs n hn x y h
    obtain ⟨r,hr,hd⟩ := cover d e S hs n hn
    rw [w] at h
    subst y
    refine ⟨r,hr,?_⟩
    rcases hd with ⟨u,v⟩|u
    · exact Or.inl ((w _ _ _ _).mpr (by rw [u,v]))
    · right
      change fee r (x.2+n • b-x.2-r • b)
      rwa [add_sub_cancel_left]
  · rintro (h | h)
    · exact ne (congrArg Prod.fst h)
    · exact price (by simpa using h)
  · intro n x y h e
    change y=(x.1+a false,x.2+b) at e
    subst y
    rcases h with h|h
    · subst x
      left
      rw [succ_nsmul,succ_nsmul]
    · right
      change fee (n+1) (x.2+b-(n+1) • b)
      rw [succ_nsmul,add_sub_add_right_eq_sub]
      exact mono n _ _ (by omega) h
  · intro n r x y h e
    change fee r (y.2-x.2-r • b) at e
    right
    rcases h with h|h
    · subst x
      have u : y.2-(n+r) • b=y.2-n • b-r • b := by rw [add_nsmul,sub_sub]
      rw [u]
      exact mono r _ _ (by omega) e
    · rw [show y.2-(n+r) • b = (x.2-n • b)+(y.2-x.2-r • b) by rw [add_nsmul]; abel]
      exact add n r _ _ h e


/- Any determined odd length requires a separate obstruction to
each half-turn, even in the presence of long even alternatives. -/
set_option maxHeartbeats 1100000 in
lemma rotation_barrier {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : k%2=1)
    (hd : Determines Ss k) (b : ℕ) (hb : 1 ≤ b) :
    ∃ S ∈ Ss, ∃ n ∈ S, n%2=1 ∧
      (∀ r ∈ S, r%2=1 → r%(2*b) ≠ (n+b)%(2*b)) ∧
      ∀ r ∈ S, r%2=0 → 2*r≤k := by
  have : NeZero (2*b) := ⟨by omega⟩
  let G := ZMod (2*b)
  let a : Bool → G := fun d => if d then 1 else 1+b
  have nb : (b : G) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at he
    omega
  have bb : (b : G) + b = 0 := by
    rw [← Nat.cast_add, show b+b = 2*b by omega, ZMod.natCast_self]
  have exp (d) (n : ℕ) :
      n • a d = (n : G) + if d then (0 : G) else if n%2=1 then (b:G) else 0 := by
    cases d
    · change n • (1+(b:G)) = (n:G) + (if n%2=1 then (b:G) else 0)
      rw [smul_add,nsmul_one]
      congr 1
      have h : (2*(n/2)) • (b:G) = 0 := by
        rw [Nat.mul_comm 2 (n/2),mul_smul,two_smul,bb,smul_zero]
      split_ifs
      · rw [show n = 2*(n/2)+1 by omega,add_smul,h,one_smul,zero_add]
      · exact (congrArg (fun i : ℕ => i • (b:G)) (show n=2*(n/2) by omega)).trans h
    · simp [a]
  let fee := fun (n : ℕ) (z : ZMod 2) => k<n ∨ (k<2*n ∧ z ≠ 0)
  by_contra bad
  refine rotation_negative hp a (1 : ZMod 2) ?_ fee (by simp [fee]) ?_ ?_ ?_ hd
  · rw [exp,exp]
    simp [hk,nb]
  · intro n m z le h
    unfold fee at h ⊢
    exact h.imp (fun _ => by omega) (fun h => ⟨by omega,h.2⟩)
  · intro n m x y hx hy
    unfold fee at hx hy ⊢
    left
    omega
  intro d e S hs n hn
  by_cases same : d=e
  · subst e
    exact ⟨n,hn,Or.inl ⟨rfl,rfl⟩⟩
  by_cases odd : n%2=1
  · by_cases big : ∃ r ∈ S, r%2=0 ∧ k<2*r
    · obtain ⟨r,hr,he,le⟩ := big
      refine ⟨r,hr,Or.inr (Or.inr ⟨le,sub_ne_zero.mpr ?_⟩)⟩
      rw [nsmul_one,nsmul_one,ne_eq,ZMod.natCast_eq_natCast_iff]
      exact fun h => show False by change n%2=r%2 at h; omega
    obtain ⟨r,hr,ro,eq⟩ : ∃ r ∈ S, r%2=1 ∧ r%(2*b)=(n+b)%(2*b) := by
      by_contra! h
      exact bad ⟨S,hs,n,hn,odd,h,fun r hr he => le_of_not_gt fun le => big ⟨r,hr,he,le⟩⟩
    have eq' : (r : G) = (n : G)+b := by
      rw [← Nat.cast_add]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
    refine ⟨r,hr,Or.inl ⟨?_,?_⟩⟩
    · rw [exp,exp,eq']
      cases d <;> cases e <;> simp [odd,ro,add_assoc,bb] at same ⊢
    · rw [nsmul_one,nsmul_one,ZMod.natCast_eq_natCast_iff]
      exact odd.trans ro.symm
  · exact ⟨n,hn,Or.inl ⟨by rw [exp,exp]; simp [odd],rfl⟩⟩


lemma common_flip (C : ℕ → Prop) {X : Type} {Ss : List (List ℕ)}
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (he : ∀ d e n, C n → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y}) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n = a ∨ n = b) ∧
      ∃ l, C l ∧ i = a+l ∧ j = b+l
    ∀ i j, bond i j → ∀ d x y, x ∈ (R d).preimage^[i] {y} →
      x ∈ (R (!d)).preimage^[i] {y} ∨ x ∈ (R (!d)).preimage^[j] {y} := by
  rintro bond _ _ ⟨S,hS,a,ha,b,hb,hall,l,hl,rfl,rfl⟩ d x y h
  obtain ⟨z,hx,hy⟩ := (pre_plus _ _ _ _ _).1 h
  have ht := he d (!d) l hl z y hy
  have h' : ∃ n ∈ S, x ∈ (R (!d)).preimage^[n] {z} := by
    cases d
    · exact (hv S hS x z).2 ⟨a,ha,hx⟩
    · exact (hv S hS x z).1 ⟨a,ha,hx⟩
  obtain ⟨n,hn,hw⟩ := h'
  rcases hall n hn with rfl | rfl
  · exact Or.inl ((pre_plus _ _ _ _ _).2 ⟨z,hw,ht⟩)
  · exact Or.inr ((pre_plus _ _ _ _ _).2 ⟨z,hw,ht⟩)

/- A discrepancy at a target yields a signed table. The first
index counts how far a real prefix has travelled. The second is
a cut in the same or another path. Taking a common step advances
both indices, whereas a matched pair of view switches changes
the cut and the sign without spending any of the real prefix. -/
set_option maxHeartbeats 1200000 in
lemma switch_lattice (C : ℕ → Prop) {X : Type} {Ss : List (List ℕ)} {k : ℕ} {w : ℕ} (hk : C (k-w))
    (R : Bool → SetRel X X) (hv : ∀ S ∈ Ss, ∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (he : ∀ d e n, C n → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y})
    (s t : X) (good : s ∈ (R true).preimage^[k] {t})
    (bad : s ∉ (R false).preimage^[k] {t}) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n=a ∨ n=b) ∧
      ∃ l, C l ∧ i=a+l ∧ j=b+l
    let I := fun i : ℕ => i+w≤k
    ∃ P : ℕ → ℕ → Bool → Prop,
      (∀ i, I i → (C (k-i) → P i i true) ∧ ¬ P i i false) ∧
      (∀ h i d n, C n → I (i+n) → P h i d → P (h+n) (i+n) d) ∧
      (∀ h i j d, I i → I j → bond i j → bond (k-w-i) (k-w-j) → P h i d → P h j (!d)) ∧
      (∀ h i d, P h i d → C h → P h i (!d)) ∧
      (∀ i a d S, S ∈ Ss → ∀ l ∈ S, C a → P (a+l) i d → ∃ r ∈ S, P (a+r) i (!d)) := by
  intro bond I
  have flip := common_flip C R hv he
  let col := fun (b d : Bool) => if d then b else !b
  have flipB (b d) : col (!b) d = !(col b d) := by cases b <;> cases d <;> rfl
  have flipD (b d) : col b (!d) = !(col b d) := by cases b <;> cases d <;> rfl
  let P := fun h i b => ∃ x z d, s ∈ (R (col b d)).preimage^[h] {x} ∧
    s ∈ (R d).preimage^[i] {x} ∧ x ∈ (R (!d)).preimage^[k-w-i] {z} ∧
    z ∈ (R false).preimage^[w] {t}
  have cross (i) (hi : I i) (d : Bool) (x z : X)
      (a : s ∈ (R d).preimage^[i] {x}) (b : x ∈ (R d).preimage^[k-w-i] {z})
      (c : z ∈ (R false).preimage^[w] {t}) : False := by
    unfold I at hi
    have e : i + (k-w-i) = k-w := by omega
    have h := (pre_plus (R d) i (k-w-i) s z).mpr ⟨x,a,b⟩
    rw [e] at h
    have u := he d false (k-w) hk s z h
    apply bad
    have done := (pre_plus (R false) (k-w) w s t).mpr ⟨z,u,c⟩
    rwa [show k-w+w = k by omega] at done
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro i hi
    constructor
    · intro ci
      unfold I at hi
      have kg : s ∈ (R true).preimage^[i+((k-w-i)+w)] {t} := by
        rwa [show i+((k-w-i)+w) = k by omega]
      obtain ⟨x,hx,hw⟩ := (pre_plus _ _ _ _ _).mp kg
      have wf := he true false _ (show C ((k-w-i)+w) by rwa [show k-w-i+w = k-i by omega]) x t hw
      obtain ⟨z,hz,wt⟩ := (pre_plus _ _ _ _ _).mp wf
      exact ⟨x,z,true,hx,hx,hz,wt⟩
    · rintro ⟨x,z,d,a,_,b,c⟩
      have eq : col false d = !d := by cases d <;> rfl
      rw [eq] at a
      exact cross i hi (!d) _ _ a b c
  · rintro h i p n hn hj ⟨x,z,d,a,b,c,e⟩
    unfold I at hj
    rw [show k-w-i = n+(k-w-(i+n)) by omega] at c
    obtain ⟨u,w,f⟩ := (pre_plus _ _ _ _ _).mp c
    exact ⟨u,z,d,(pre_plus _ _ _ _ _).mpr ⟨x,a,he _ _ n hn _ _ w⟩,
      (pre_plus _ _ _ _ _).mpr ⟨x,b,he _ _ n hn _ _ w⟩,f,e⟩
  · rintro h i j p hi _ ij rev ⟨x,z,d,a,b,c,e⟩
    have v := (flip _ _ ij d s x b).resolve_left (fun f => cross i hi (!d) x z f c e)
    have w := (flip _ _ rev (!d) x z c).resolve_left (fun f => cross i hi d x z b (by simpa using f) e)
    exact ⟨x,z,!d,by rwa [flipB,flipD,Bool.not_not],v,w,e⟩
  · rintro h i p ⟨x,z,d,a,b,c,e⟩ u
    exact ⟨x,z,d,he _ _ _ u _ _ a,b,c,e⟩
  · rintro i a p S hS l hl even ⟨x,z,d,b,c,e,f⟩
    obtain ⟨u,g,h⟩ := (pre_plus _ _ _ _ _).mp b
    have sw : ∃ r ∈ S, u ∈ (R (!(col p d))).preimage^[r] {x} := by
      cases hc : col p d
      · rw [hc] at h
        exact (hv S hS u x).mpr ⟨l,hl,h⟩
      · rw [hc] at h
        exact (hv S hS u x).mp ⟨l,hl,h⟩
    obtain ⟨r,hr,q⟩ := sw
    exact ⟨r,hr,x,z,d,(pre_plus _ _ _ _ _).mpr ⟨u,he _ _ a even _ _ g,
      by rwa [flipB]⟩,c,e,f⟩


/- On a connected arithmetic progression of cuts, the sign is
forced. In particular two positions with the same index modulo
four give identical columns of the signed table. -/
set_option maxHeartbeats 1200000 in
lemma table_band {K : ℕ} (hk : 5 ≤ K)
    (P : ℕ → ℕ → Bool → Prop) (G : ℕ → ℕ → Prop) :
    let I := fun i : ℕ => i%2=1 ∧ i+2≤K
    (∀ T : ℕ → Prop, (∃ i, I i ∧ T i) →
      (∀ i j, I i → I j → G i j → T i → T j) → ∀ i, I i → T i) →
    (∀ i, I i → P i i true ∧ ¬ P i i false) →
    (∀ h i j d, I i → I j → G i j → P h i d → P h j (!d)) →
    (∀ i, I (i+2) → ∀ d, P 1 i d → P 3 (i+2) d) →
      ∀ u v, I u → I v → u%4=v%4 → ¬ P u v false := by
  intro I span diag flip slide
  classical
  have col (a) (ha : I a) : ∃ c : ℕ → Bool, c a = true ∧
      (∀ i j, I i → I j → G i j → c j = !c i) ∧
      ∀ i, I i → ∀ d, P a i d ↔ c i = d := by
    let c := fun i => decide (P a i true)
    have uniq (i) (hi : I i) (p : P a i true) (q : P a i false) : False := by
      have h := span (fun j => P a j true ∧ P a j false) ⟨i,hi,p,q⟩ (by
        intro l r hl hr g e
        exact ⟨flip a l r false hl hr g e.2,flip a l r true hl hr g e.1⟩) a ha
      exact (diag a ha).2 h.2
    have both := span (fun i => ∃ d, P a i d) ⟨a,ha,true,(diag a ha).1⟩ (by
      rintro l r hl hr g ⟨d,h⟩
      exact ⟨!d,flip a l r d hl hr g h⟩)
    have spec (i) (hi : I i) (d) : P a i d ↔ c i = d := by
      obtain ⟨t,h⟩ := both i hi
      have no : ¬ P a i (!t) := by
        cases t
        · exact fun u => uniq i hi u h
        · exact uniq i hi h
      cases t <;> cases d <;> simp only [Bool.not_true,Bool.not_false] at no <;> simp [c,h,no]
    refine ⟨c,(spec a ha true).mp (diag a ha).1,?_,spec⟩
    intro i j hi hj g
    exact (spec j hj _).mp (flip a i j _ hi hj g ((spec i hi _).mpr rfl))
  obtain ⟨c,hc,cs,cp⟩ := col 1 (by unfold I; omega)
  obtain ⟨e,_,es,ep⟩ := col 3 (by unfold I; omega)
  have alt := alternating hk G span c e hc cs es (by
    intro i hi
    have ii : I i := by unfold I at *; omega
    exact (ep _ hi _).mp (slide i hi _ ((cp _ ii _).mpr rfl)))
  intro u v hu hv same h
  have eq : e u = e v := by
    have eq' := alt u hu
    rw [same,← alt v hv] at eq'
    cases a : e u <;> cases b : e v <;> first | rfl | simp [a,b] at eq'
  have bad := span (fun i => ∃ d, P u i d ∧ (d = e i ↔ false = e v)) ⟨v,hv,false,h,Iff.rfl⟩ (by
    rintro i j hi hj g ⟨d,hp,hd⟩
    refine ⟨!d,flip u i j d hi hj g hp,?_⟩
    rw [es i j hi hj g]
    exact (show ((!d) = !e i) ↔ d = e i by simp).trans hd) u hu
  obtain ⟨d,hp,hd⟩ := bad
  rw [eq] at hd
  cases d
  · exact (diag u hu).2 hp
  · cases he : e v <;> simp [he] at hd


/- An obstruction can be local. The common lengths C can include
any powers already proved equal. The progression f only needs one
view supported on a single class of alternating cuts. -/
lemma band_forces (C : ℕ → Prop) {X : Type} {Ss : List (List ℕ)} {k w K c : ℕ}
    (hk : C (k-w)) (hz : C 0) (hc : C c) (len : 5 ≤ K)
    (R : Bool → SetRel X X) (hv : ∀ S ∈ Ss, ∀ x y,
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (he : ∀ d e n, C n → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y})
    (f : ℕ → ℕ) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n=a ∨ n=b) ∧
      ∃ l, C l ∧ i=a+l ∧ j=b+l
    let I := fun i : ℕ => i%2=1 ∧ i+2≤K
    let G := fun i j => bond (f i) (f j) ∧ bond (k-w-f i) (k-w-f j)
    (∀ i, I i → f i+w≤k ∧ C (k-f i)) →
    (∀ i, I (i+2) → f (i+2)=f i+c) →
    (∀ T : ℕ → Prop, (∃ i, I i ∧ T i) →
      (∀ i j, I i → I j → G i j → T i → T j) → ∀ i, I i → T i) →
    (∃ S ∈ Ss, ∃ u, I u ∧ f u ∈ S ∧ ∀ l ∈ S, ∃ i, I i ∧ u%4=i%4 ∧ f i=l) →
    ∀ s t, s ∈ (R true).preimage^[k] {t} → s ∈ (R false).preimage^[k] {t} := by
  intro bond I G hi next span wall s t good
  by_contra bad
  obtain ⟨P,diag,step,flip,_,sw⟩ := switch_lattice C hk R hv he s t good bad
  let Q := fun u v => P (f u) (f v)
  have force := table_band len Q G span (by
    intro i ii
    have e := diag (f i) (hi i ii).1
    exact ⟨e.1 (hi i ii).2,e.2⟩) (by
    intro h i j d ii ij g
    exact flip _ _ _ d (hi i ii).1 (hi j ij).1 g.1 g.2) (by
    intro i ii d h
    unfold Q
    have h3 := next 1 (by unfold I; omega)
    rw [h3,next i ii]
    exact step _ _ _ _ hc (by rw [← next i ii]; exact (hi _ ii).1) h)
  obtain ⟨S,hS,u,iu,hu,all⟩ := wall
  have hp := (diag (f u) (hi u iu).1).1 (hi u iu).2
  obtain ⟨l,hl,e⟩ := sw (f u) 0 true S hS (f u) hu hz (by simpa using hp)
  obtain ⟨i,ii,e',rfl⟩ := all l hl
  exact force i u ii iu e'.symm (by simpa [Q] using e)


lemma singleton_swap {c : ℕ} {X : Type} {Ss : List (List ℕ)}
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (hc : ∃ S ∈ Ss, c ∈ S ∧ ∀ l ∈ S, l = c) :
    ∀ d e n, c ∣ n → ∀ x y,
      x ∈ (R d).preimage^[n] {y} → x ∈ (R e).preimage^[n] {y} := by
  obtain ⟨S,hS,hs,hall⟩ := hc
  have step (d e : Bool) (x y : X) (h : x ∈ (R d).preimage^[c] {y}) :
      x ∈ (R e).preimage^[c] {y} := by
    have hh (a : Bool) : x ∈ (R a).preimage^[c] {y} ↔
        ∃ n ∈ S, x ∈ (R a).preimage^[n] {y} := by
      refine ⟨fun u => ⟨c,hs,u⟩,?_⟩
      rintro ⟨n,hn,h'⟩
      rwa [hall n hn] at h'
    rw [hh] at h ⊢
    cases d <;> cases e
    · exact h
    · exact (hv S hS x y).mpr h
    · exact (hv S hS x y).1 h
    · exact h
  intro d e n hn x y
  obtain ⟨m,rfl⟩ := hn
  induction m generalizing y with
  | zero => exact id
  | succ m ih =>
    rw [Nat.mul_succ,pre_plus,pre_plus]
    rintro ⟨z,hx,hy⟩
    exact ⟨z,ih _ hx,step d e z y hy⟩

lemma band_mod {K c : ℕ} (f : ℕ → ℕ) :
    let I := fun i : ℕ => i%2=1 ∧ i+2≤K
    (∀ i, I (i+2) → f (i+2)=f i+c) →
      ∀ u v, I u → I v → u%4≠v%4 → f v%(2*c)=(f u+c)%(2*c) := by
  intro I next u v hu hv ne
  let G := ZMod (2*c)
  have cc : (c:G)+c=0 := by
    rw [← Nat.cast_add,show c+c=2*c by omega,ZMod.natCast_self]
  have calcF (i) (hi : I i) : (f i:G)=(f 1:G) + if i%4=1 then (0:G) else (c:G) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i=1
      · simp [h]
      unfold I at hi
      have prev : I (i-2) := by unfold I; omega
      have eq : i-2+2=i := by omega
      have nx := next (i-2) (by rw [eq]; exact hi)
      rw [eq] at nx
      rw [nx,Nat.cast_add,ih (i-2) (by omega) prev,add_assoc]
      split_ifs <;> first | omega | simp [cc]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_add,calcF u hu,calcF v hv,add_assoc]
  unfold I at hu hv
  split_ifs <;> first | omega | simp [cc]


/- A local criterion with arbitrary singleton c. The odd lengths
that can obstruct the half-turn need only lie in the progression
f 1, f 3, ... . Paired views need to connect its cuts, not the
whole interval of lengths. -/
lemma band_iff {Ss : List (List ℕ)} {k c w K : ℕ}
    (hp : ∀ S ∈ Ss, ∀ l ∈ S, 1 ≤ l) (hk : k%2=1)
    (hc : ∃ S ∈ Ss, c ∈ S ∧ ∀ l ∈ S, l=c)
    (hw : c ∣ k-w) (len : 5 ≤ K) (f : ℕ → ℕ) :
    let bond := fun i j : ℕ => ∃ S ∈ Ss, ∃ a ∈ S, ∃ b ∈ S, (∀ n ∈ S, n=a ∨ n=b) ∧
      ∃ l, c ∣ l ∧ i=a+l ∧ j=b+l
    let I := fun i : ℕ => i%2=1 ∧ i+2≤K
    let G := fun i j => bond (f i) (f j) ∧ bond (k-w-f i) (k-w-f j)
    (∀ i, I i → f i+w≤k ∧ c ∣ k-f i ∧ f i%2=1) →
    (∀ i, I (i+2) → f (i+2)=f i+c) →
    (∀ T : ℕ → Prop, (∃ i, I i ∧ T i) →
      (∀ i j, I i → I j → G i j → T i → T j) → ∀ i, I i → T i) →
    (∀ S ∈ Ss, (∃ n ∈ S, n%2=1) → (∀ r ∈ S, r%2=0 → 2*r≤k) →
      ∀ l ∈ S, ∃ i, I i ∧ f i=l) →
    (Determines Ss k ↔
      ∃ S ∈ Ss, ∃ n ∈ S, n%2=1 ∧
        (∀ r ∈ S, r%2=1 → r%(2*c) ≠ (n+c)%(2*c)) ∧
        ∀ r ∈ S, r%2=0 → 2*r≤k) := by
  intro bond I G hi next span cover
  have pc : 1 ≤ c := by
    obtain ⟨S,hS,h,_⟩ := hc
    exact hp _ hS _ h
  refine ⟨fun hd => rotation_barrier hp hk hd c pc,?_⟩
  rintro ⟨S,hS,n,hn,odd,miss,small⟩
  have supp := cover S hS ⟨n,hn,odd⟩ small
  obtain ⟨u,hu,eu⟩ := supp n hn
  have wall : ∃ S ∈ Ss, ∃ u, I u ∧ f u ∈ S ∧ ∀ l ∈ S, ∃ i, I i ∧ u%4=i%4 ∧ f i=l := by
    refine ⟨S,hS,u,hu,eu.symm ▸ hn,?_⟩
    intro r hr
    obtain ⟨i,h,e⟩ := supp r hr
    refine ⟨i,h,?_,e⟩
    by_contra ne
    have eq := band_mod f next u i hu h ne
    rw [e,eu] at eq
    exact miss r hr (e ▸ (hi i h).2.2) eq
  by_contra hn
  obtain ⟨m,E,s,t,hv,ht,hf⟩ := finite_failure hn
  let R : Bool → SetRel (Fin m) (Fin m) := fun d => {z | E d z.1 z.2}
  have path (d : Bool) (n : ℕ) (x y : Fin m) :
      x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one, Walk]
      exact exists_congr fun z => and_congr_right fun _ => ih z
  have hv' (S : List ℕ) (hS : S ∈ Ss) (x y : Fin m) :
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}) := by
    simp only [path]
    exact hv S hS x y
  exact hf ((path _ _ _ _).1 (band_forces (fun n => c ∣ n) hw (dvd_zero c) (dvd_refl c)
    len R hv' (singleton_swap R hv' hc) f (fun i h => ⟨(hi i h).1,(hi i h).2.1⟩)
    next span wall s t ((path _ _ _ _).2 ht)))


lemma strip_period {A : Sort*} (f : ℕ → A) {lo hi h : ℕ}
    (step : ∀ i, lo ≤ i → i+h ≤ hi → f i = f (i+h))
    {i j : ℕ} (li : lo ≤ i) (ui : i ≤ hi) (lj : lo ≤ j) (uj : j ≤ hi)
    (eq : i ≡ j [MOD h]) : f i = f j := by
  have walk (x y : ℕ) (le : x ≤ y) (l : lo ≤ x) (u : y ≤ hi)
      (e : x ≡ y [MOD h]) : f x = f y := by
    obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' le).mp e
    have he : y = x+h*a := by omega
    rw [he] at u ⊢
    clear he ha e le
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ,← Nat.add_assoc] at u ⊢
      exact (ih (by omega)).trans (step _ (by omega) u)
  rcases le_total i j with le|le
  · exact walk _ _ le li uj eq
  exact (walk _ _ le lj ui eq.symm).symm

lemma strip_step {x y u v x' y' u' v' : Prop}
    (ae : x ∨ x' ↔ u ∨ u') (be : y ∨ y' ↔ v ∨ v')
    (a : ¬ (x ∧ v)) (b : ¬ (u ∧ y)) (a' : ¬ (x' ∧ v')) (b' : ¬ (u' ∧ y')) :
    (x ∧ y ∨ u ∧ v) ↔ (x' ∧ y' ∨ u' ∧ v') := by tauto

lemma strip_phase {lo hi h i : ℕ} (li : lo ≤ i) (ui : i ≤ hi)
    (X Y U V P Q : ℕ → Prop)
    (seed : X i ∧ Y i)
    (conf : ∀ j, lo ≤ j → j ≤ hi → ¬ (X j ∧ V j) ∧ ¬ (U j ∧ Y j) ∧ ¬ (P j ∧ Q j))
    (step : ∀ j, lo ≤ j → j+h ≤ hi →
      ((X j ∨ X (j+h)) ↔ (U j ∨ U (j+h))) ∧
      ((Y j ∨ Y (j+h)) ↔ (V j ∨ V (j+h))) ∧
      ((X j ∨ X (j+h)) ↔ (P j ∨ P (j+h))) ∧
      ((Y j ∨ Y (j+h)) ↔ (Q j ∨ Q (j+h)))) :
    (∀ j, lo ≤ j → j+h ≤ hi → j ≡ i [MOD h] → (P j ↔ ¬ P (j+h))) ∧
    (∀ a b, lo ≤ a → a ≤ hi → lo ≤ b → b ≤ hi → a ≡ i [MOD h] →
      a ≡ b [MOD 2*h] → (P a ↔ P b)) := by
  let Z := fun j => (X j ∧ Y j ∨ U j ∧ V j)
  have next (j) (lj : lo ≤ j) (uj : j+h ≤ hi) : Z j = Z (j+h) := by
    obtain ⟨e,f,_⟩ := step _ lj uj
    obtain ⟨a,b,_⟩ := conf j lj (by omega)
    obtain ⟨a',b',_⟩ := conf (j+h) (by omega) uj
    exact propext (strip_step e f a b a' b')
  have flip (j) (lj : lo ≤ j) (uj : j+h ≤ hi) (e : j ≡ i [MOD h]) :
      P j ↔ ¬ P (j+h) := by
    have z : Z j := (strip_period Z next lj (by omega) li ui e).mpr (.inl seed)
    obtain ⟨a,b,c,d⟩ := step _ lj uj
    have p := c.mp (show X j ∨ X (j+h) from z.elim (fun t => .inl t.1) (fun t => a.mpr (.inl t.1)))
    have q := d.mp (show Y j ∨ Y (j+h) from z.elim (fun t => .inl t.2) (fun t => b.mpr (.inl t.2)))
    have g := (conf j lj (by omega)).2.2
    have g' := (conf (j+h) (by omega) uj).2.2
    clear a b c d z
    tauto
  refine ⟨flip,?_⟩
  intro a b la ua lb ub e f
  let W := fun j => j ≡ i [MOD h] → P j
  have per (j) (lj : lo ≤ j) (uj : j+2*h ≤ hi) : W j = W (j+2*h) := by
    have eq : j ≡ j+h [MOD h] := by simp [Nat.ModEq]
    have eq' : j+h ≡ j+h+h [MOD h] := by simp [Nat.ModEq]
    rw [show j+2*h=j+h+h by omega]
    apply propext
    constructor
    · intro t t'
      have u := eq.trans (eq'.trans t')
      exact not_not.mp ((flip (j+h) (by omega) (by omega) (eq'.trans t')).not.mp
        ((flip j lj (by omega) u).mp (t u)))
    intro t t'
    have u := eq.symm.trans t'
    exact (flip j lj (by omega) t').mpr ((flip (j+h) (by omega) (by omega) u).not.mpr
      (not_not.mpr (t (eq'.symm.trans u))))
  have eq := strip_period W per la ua lb ub f
  have t := (f.of_dvd (dvd_mul_left h 2)).symm.trans e
  exact ⟨fun v => (eq.mp fun _ => v) t,fun v => (eq.mpr fun _ => v) e⟩


lemma strip_paths {X : Type} (E F : SetRel X X) {h r n : ℕ}
    (pair : ∀ x y, (x ∈ E.preimage^[r] {y} ∨ x ∈ E.preimage^[r+h] {y}) ↔
      (x ∈ F.preimage^[r] {y} ∨ x ∈ F.preimage^[r+h] {y}))
    (eq : ∀ x y, x ∈ F.preimage^[h] {y} ↔ x ∈ E.preimage^[h] {y})
    (x y : X) (rn : r ≤ n) :
    let U := fun p => ∃ z, x ∈ F.preimage^[r] {z} ∧ z ∈ E.preimage^[p-r] {y}
    let V := fun p => ∃ z, x ∈ E.preimage^[p-r] {z} ∧ z ∈ F.preimage^[r] {y}
    ((x ∈ E.preimage^[n] {y} ∨ x ∈ E.preimage^[n+h] {y}) ↔ U n ∨ U (n+h)) ∧
    ((x ∈ E.preimage^[n] {y} ∨ x ∈ E.preimage^[n+h] {y}) ↔ V n ∨ V (n+h)) := by
  intro U V
  have left : (x ∈ E.preimage^[n] {y} ∨ x ∈ E.preimage^[n+h] {y}) ↔ U n ∨ U (n+h) := by
    have more : U (n+h) ↔ ∃ z, x ∈ F.preimage^[r+h] {z} ∧ z ∈ E.preimage^[n-r] {y} := by
      dsimp [U]
      rw [show n+h-r=h+(n-r) by omega]
      simp only [pre_plus E h (n-r),pre_plus F r h,eq]
      constructor
      · rintro ⟨a,ha,b,hb,hc⟩
        exact ⟨b,⟨a,ha,hb⟩,hc⟩
      rintro ⟨b,⟨a,ha,hb⟩,hc⟩
      exact ⟨a,ha,b,hb,hc⟩
    rw [more]
    have t (p) : x ∈ E.preimage^[p+(n-r)] {y} ↔
        ∃ z, x ∈ E.preimage^[p] {z} ∧ z ∈ E.preimage^[n-r] {y} := pre_plus _ _ _ _ _
    have t₁ := t r
    have t₂ := t (r+h)
    rw [show r+(n-r)=n by omega] at t₁
    rw [show r+h+(n-r)=n+h by omega] at t₂
    dsimp [U]
    rw [t₁,t₂,← exists_or,← exists_or]
    exact exists_congr fun z => by rw [← or_and_right,← or_and_right,pair]
  refine ⟨left,?_⟩
  have more : V (n+h) ↔ ∃ z, x ∈ E.preimage^[n-r] {z} ∧ z ∈ F.preimage^[r+h] {y} := by
    dsimp [V]
    rw [show n+h-r=n-r+h by omega,show r+h=h+r by omega]
    simp only [pre_plus E (n-r) h,pre_plus F h r,eq]
    constructor
    · rintro ⟨b,⟨a,ha,hb⟩,hc⟩
      exact ⟨a,ha,b,hb,hc⟩
    rintro ⟨a,ha,b,hb,hc⟩
    exact ⟨b,⟨a,ha,hb⟩,hc⟩
  rw [more]
  have t (p) : x ∈ E.preimage^[n-r+p] {y} ↔
      ∃ z, x ∈ E.preimage^[n-r] {z} ∧ z ∈ E.preimage^[p] {y} := pre_plus _ _ _ _ _
  have t₁ := t r
  have t₂ := t (r+h)
  rw [show n-r+r=n by omega] at t₁
  rw [show n-r+(r+h)=n+h by omega] at t₂
  dsimp [V]
  rw [t₁,t₂,← exists_or,← exists_or]
  exact exists_congr fun z => by rw [← and_or_left,← and_or_left,pair]


lemma phase_wire {X : Type} (E F : SetRel X X) {h r k i : ℕ}
    (eq : ∀ x y, x ∈ F.preimage^[h] {y} ↔ x ∈ E.preimage^[h] {y})
    (eq' : ∀ x y, x ∈ E.preimage^[k-r] {y} → x ∈ F.preimage^[k-r] {y})
    (good : ∀ n, r ≤ n → n+r ≤ k → ∀ x y, (x ∈ E.preimage^[n] {y} ∨
      x ∈ E.preimage^[n+h] {y}) ↔ (x ∈ F.preimage^[n] {y} ∨ x ∈ F.preimage^[n+h] {y}))
    (s t z : X) (no : s ∉ F.preimage^[k] {t}) (li : r ≤ i) (ui : i+r ≤ k)
    (atI : s ∈ E.preimage^[i] {z}) (endI : z ∈ E.preimage^[k-i] {t}) :
    let P := fun j => s ∈ F.preimage^[j] {z}
    (∀ j, r ≤ j → j+h ≤ k-r → j ≡ i [MOD h] → (P j ↔ ¬ P (j+h))) ∧
    (∀ a b, r ≤ a → a ≤ k-r → r ≤ b → b ≤ k-r → a ≡ i [MOD h] →
      a ≡ b [MOD 2*h] → (P a ↔ P b)) := by
  intro P
  let A := fun j => s ∈ E.preimage^[j] {z}
  let B := fun j => z ∈ E.preimage^[k-j] {t}
  let U := fun j => ∃ w, s ∈ F.preimage^[r] {w} ∧ w ∈ E.preimage^[j-r] {z}
  let V := fun j => ∃ w, z ∈ E.preimage^[k-j-r] {w} ∧ w ∈ F.preimage^[r] {t}
  let Q := fun j => z ∈ F.preimage^[k-j] {t}
  apply strip_phase li (by omega : i ≤ k-r) A B U V P Q ⟨atI,endI⟩
  · intro j lj uj
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,w,v,b⟩
      apply no
      have e := (pre_plus E _ _ s w).mpr ⟨z,u,v⟩
      rw [show j+(k-j-r)=k-r by omega] at e
      have c := (pre_plus F _ _ s t).mpr ⟨w,eq' s w e,b⟩
      rwa [show k-r+r=k by omega] at c
    · rintro ⟨⟨w,a,u⟩,v⟩
      apply no
      have e := (pre_plus E _ _ w t).mpr ⟨z,u,v⟩
      rw [show j-r+(k-j)=k-r by omega] at e
      have c := (pre_plus F _ _ s t).mpr ⟨w,a,eq' w t e⟩
      rwa [show r+(k-r)=k by omega] at c
    · rintro ⟨a,b⟩
      apply no
      have c := (pre_plus F j (k-j) s t).mpr ⟨z,a,b⟩
      rwa [show j+(k-j)=k by omega] at c
  intro j lj uj
  have paths := fun x y n (le : r ≤ n) =>
    strip_paths E F (good r le_rfl (by omega)) eq x y le
  refine ⟨(paths s z j lj).1,?_,good j lj (by omega) s z,?_⟩
  · have v := (paths z t (k-(j+h)) (by omega)).2
    dsimp only at v
    rw [show k-(j+h)+h=k-j by omega] at v
    exact or_comm.trans (v.trans or_comm)
  have q := good (k-(j+h)) (by omega) (by omega) z t
  rw [show k-(j+h)+h=k-j by omega] at q
  exact or_comm.trans (q.trans or_comm)


lemma strip_lift {A : Type} (f : ℕ → A) {lo hi h : ℕ} (ph : 0 < h)
    (room : lo+h ≤ hi+1)
    (step : ∀ i, lo ≤ i → i+h ≤ hi → f i = f (i+h)) :
    ∃ g : ℤ → A, Function.Periodic g h ∧
      (∀ i, lo ≤ i → i ≤ hi → f i = g i) ∧
      ∀ n : ℕ, lo+h+n ≤ hi+1 → (∀ i, lo ≤ i → i < lo+h → f i = f (i+n)) →
        Function.Periodic g n := by
  let rep := fun x : ℤ => lo+((x-lo)%h).toNat
  let g := fun x => f (rep x)
  have lo' (x) : lo ≤ rep x := Nat.le_add_right .. 
  have hi' (x) : rep x < lo+h := by
    have := Int.emod_lt_of_pos (x-lo) (by omega : 0 < (h:ℤ))
    dsimp [rep]
    omega
  have per : Function.Periodic g h := by
    intro x
    simp [g,rep,show x+h-lo=x-lo+h by ring]
  have agree (i : ℕ) (a : lo ≤ i) (b : i ≤ hi) : f i = g i := by
    refine strip_period f step a b (lo' i) (by have := hi' i; omega) ?_
    dsimp [rep]
    rw [← Int.ofNat_sub a,← Int.natCast_emod,Int.toNat_natCast]
    have e : (i-lo)%h ≡ i-lo [MOD h] := by simp [Nat.ModEq]
    simpa [Nat.add_sub_of_le a] using (e.add_left lo).symm
  have proj (x : ℤ) : g (rep x) = g x := by
    have e := periodic_mod (f := fun t => g ((lo:ℤ)+t)) (d := h)
      (fun t => by dsimp; rw [← add_assoc,per]) (x-lo)
    have z := Int.emod_nonneg (x-lo) (by omega : (h:ℤ) ≠ 0)
    rw [show (lo:ℤ)+(x-lo)=x by ring] at e
    simpa [rep,Int.toNat_of_nonneg z] using e
  refine ⟨g,per,agree,?_⟩
  intro n hn sn x
  have b := hi' x
  have a := lo' x
  have q := sn _ a b
  rw [agree _ a (by omega),agree _ (by omega) (by omega),proj,Nat.cast_add (rep x) n] at q
  have nper : Function.Periodic (fun t => g ((lo:ℤ)+t+n)) (h:ℤ) := by
    intro t
    dsimp
    rw [show (lo:ℤ)+(t+h)+n=lo+t+n+h by ring,per]
  have p := periodic_mod nper (x-lo)
  rw [show (lo:ℤ)+(x-lo)=x by ring] at p
  have z := Int.emod_nonneg (x-lo) (by omega : (h:ℤ) ≠ 0)
  rw [← p,q]
  simp [rep,Int.toNat_of_nonneg z]


lemma strip_mark {X : Type} (E F : SetRel X X) {h r k : ℕ}
    (common : ∀ n, h ∣ n → ∀ x y, x ∈ E.preimage^[n] {y} → x ∈ F.preimage^[n] {y})
    (eq : ∀ x y, x ∈ F.preimage^[h] {y} ↔ x ∈ E.preimage^[h] {y})
    (hr : h ∣ k-r)
    (good : ∀ n, r ≤ n → n+r ≤ k → ∀ x y, (x ∈ E.preimage^[n] {y} ∨
      x ∈ E.preimage^[n+h] {y}) ↔ (x ∈ F.preimage^[n] {y} ∨ x ∈ F.preimage^[n+h] {y}))
    (v : ℕ → X) (path : ∀ i, i<k → (v i,v (i+1)) ∈ E)
    (no : v 0 ∉ F.preimage^[k] {v k}) :
    let f := fun i => v 0 ∈ F.preimage^[i] {v i}
    (∀ i, i≤k → h ∣ i → f i) ∧ (∀ i, i≤k → h ∣ k-i → ¬f i) ∧
    ∀ i n m, r ≤ i → i+n+h+r ≤ k → i+m+h+r ≤ k →
      n ≡ m [MOD 2*h] → v i ∈ F.preimage^[m] {v (i+n)} → f i = f (i+n) := by
  intro f
  have pre (i) (hi : i ≤ k) : v 0 ∈ E.preimage^[i] {v i} := by
    simpa using chain_cut path 0 i (by omega)
  have post (i) (hi : i ≤ k) : v i ∈ E.preimage^[k-i] {v k} := by
    simpa only [Nat.add_sub_of_le hi] using chain_cut path i (k-i) (by omega)
  refine ⟨fun i hi di => common _ di _ _ (pre i hi),?_,?_⟩
  · intro i hi di e
    have t := (pre_plus F i (k-i) (v 0) (v k)).mpr ⟨v i,e,common _ di _ _ (post i hi)⟩
    exact no (by rwa [Nat.add_sub_of_le hi] at t)
  intro i n m li ui um mod' e
  have alt (j) (lj : r ≤ j) (uj : j+r ≤ k) :=
    phase_wire E F eq (common _ hr) good (v 0) (v k) (v j) no lj uj
      (pre _ (by omega)) (post _ (by omega))
  have u := alt i li (by omega)
  have w := alt (i+n) (by omega) (by omega)
  have switch (p : ℕ) (lp : i ≤ p) (up : p ≤ i+h) (ap : p ≡ i [MOD h])
      (a : v 0 ∈ F.preimage^[p] {v i}) : v 0 ∈ F.preimage^[p+n] {v (i+n)} := by
    apply (w.2 (p+n) (p+m) (by omega) (by omega) (by omega) (by omega)
      (ap.add_right n) (mod'.add_left p)).mpr
    exact (pre_plus _ _ _ _ _).mpr ⟨v i,a,e⟩
  refine propext ⟨switch i le_rfl (by omega) (by rfl),?_⟩
  intro y
  by_contra x
  have x' := not_not.mp ((u.1 i li (by omega) (by rfl)).not.mp x)
  have z := switch (i+h) (by omega) le_rfl (by simp [Nat.ModEq]) x'
  rw [show i+h+n=i+n+h by omega] at z
  exact (w.1 _ (by omega) (by omega) (show i+n ≡ i+n [MOD h] by rfl)).mp y z


/- On the inner interval, a discrepancy gives a phase invariant under
every view whose lengths fit and agree modulo twice the step. -/
lemma strip_div {X : Type} {Ss : List (List ℕ)} {h r k : ℕ}
    (ph : 0<h) (room : 2*r+2*h ≤ k) (hr : h ∣ k-r)
    (sg : ∃ S∈Ss, h∈S ∧ ∀ n∈S, n=h)
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (good : ∀ n, r ≤ n → n+r ≤ k → ∀ x y, (x ∈ (R true).preimage^[n] {y} ∨
      x ∈ (R true).preimage^[n+h] {y}) ↔
      (x ∈ (R false).preimage^[n] {y} ∨ x ∈ (R false).preimage^[n+h] {y}))
    (s t : X) (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t}) :
    ∃ d : ℕ, 0 < d ∧ d ∣ h ∧ ¬d ∣ k ∧ ∀ S∈Ss, ∀ n∈S,
      (∀ m∈S, 2*r+2*h+m ≤ k+1 ∧ n ≡ m [MOD 2*h]) → d ∣ n := by
  obtain ⟨v,rfl,rfl,path⟩ := (chain_realize _ _ _ _).mp yes
  let f := fun i => v 0 ∈ (R false).preimage^[i] {v i}
  have sw := singleton_swap R hv sg
  obtain ⟨good₀,bad,step⟩ := strip_mark (R true) (R false) (sw true false)
    (fun x y => ⟨sw _ _ h (dvd_refl h) x y,sw _ _ h (dvd_refl h) x y⟩) hr good v path no
  obtain ⟨g,per,ok,lift'⟩ := strip_lift f (lo:=r) (hi:=k-r-h) ph (by omega) (by
    intro i li ui
    exact step i h h li (by omega) (by omega) (by rfl)
      (sw true false _ (dvd_refl h) _ _ (chain_cut path i h (by omega))))
  obtain ⟨d,pd,_,pr,dvd⟩ := least_cycle g ph per
  refine ⟨d,pd,dvd _ per,?_,?_⟩
  · intro div
    have dr := Nat.dvd_sub div (dvd_trans (dvd _ per) hr)
    rw [show k-(k-r)=r by omega] at dr
    let i := h*(r/h)+h
    have lr : r ≤ i ∧ i ≤ r+h := by
      have := Nat.mod_add_div r h
      have := Nat.mod_lt r ph
      dsimp only [i]
      omega
    have hi : h ∣ i := dvd_add (dvd_mul_right _ _) (dvd_refl _)
    have gz (a : ℕ) (ha : d ∣ a) : g a = g 0 := by
      obtain ⟨b,rfl⟩ := ha
      simpa [mul_comm] using pr.int_mul (b:ℤ) 0
    have e : f i = f r := by
      rw [ok i lr.1 (by omega),ok r le_rfl (by omega),
        gz _ (dvd_trans (dvd _ per) hi),gz _ dr]
    exact bad r (by omega) hr (e.mp (good₀ _ (by omega) hi))
  intro S hS n hn small
  apply dvd
  apply lift' n (by have := (small _ hn).1; omega)
  intro i li ui
  have u := (small _ hn).1
  obtain ⟨m,hm,p⟩ := (hv S hS (v i) (v (i+n))).1 ⟨n,hn,chain_cut path i n (by omega)⟩
  have w := small m hm
  exact step i n m li (by omega) (by omega) w.2 p


/- Treat a pair with fixed difference h as a common power on
the image of I ∪ E^h. A bounded gcd computation propagates pairs. -/
lemma strip_spread {X : Type} (E F : SetRel X X) {h n a : ℕ}
    (eq : E.preimage^[h] = F.preimage^[h])
    (C : ℕ → Prop) (pa : 0 < a) (ha : C a) (room : a ≤ n+1)
    (gcd : ∀ d : ℕ, 0 < d → d ∣ a → (∀ b, C b → a+b ≤ n+1 → d ∣ b) → d ∣ n)
    (view : ∀ i, C i → ∀ A, E.preimage^[i] A ∪ E.preimage^[i+h] A =
      F.preimage^[i] A ∪ F.preimage^[i+h] A) :
    ∀ x y, (x ∈ E.preimage^[n] {y} ∨ x ∈ E.preimage^[n+h] {y}) ↔
      (x ∈ F.preimage^[n] {y} ∨ x ∈ F.preimage^[n+h] {y}) := by
  let T := fun A => A ∪ E.preimage^[h] A
  have ex (R : SetRel X X) (e : E.preimage^[h] = R.preimage^[h]) (i) (A : Set X) :
      R.preimage^[i] (T A) = R.preimage^[i] A ∪ R.preimage^[i+h] A := by
    have sp (j : ℕ) (B : Set X) : R.preimage^[j] (A ∪ B) =
        R.preimage^[j] A ∪ R.preimage^[j] B := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply',ih,SetRel.preimage_union]
    dsimp only [T]
    rw [e,sp,Function.iterate_add_apply]
  have shift (i) (A : Set X) : F.preimage^[i] (T A) = T (F.preimage^[i] A) := by
    rw [ex F eq]
    dsimp only [T]
    rw [eq,add_comm i h,Function.iterate_add_apply]
  intro x y
  let f := fun j => E.preimage^[j] (F.preimage^[n-j] (T {y}))
  have move (b) (cb : C b) (j) (le : j+b ≤ n) : f j = f (j+b) := by
    dsimp only [f]
    rw [show n-j=b+(n-(j+b)) by omega,Function.iterate_add_apply F.preimage,
      Function.iterate_add_apply E.preimage]
    rw [shift (n-(j+b)),ex F eq,ex E rfl,view b cb]
  obtain ⟨g,per,ok,lift'⟩ := strip_lift f (lo:=0) (hi:=n) pa (by omega)
    (fun j _ => move a ha j)
  obtain ⟨d,pd,_,pr,dv⟩ := least_cycle g pa per
  have dn := gcd d pd (dv _ per) (fun b cb hb =>
    dv b (lift' _ (by omega) (fun j _ lt => move b cb j (by omega))))
  have q : f n = f 0 := by
    rw [ok n (by omega) le_rfl,ok 0 le_rfl (by omega),Nat.cast_zero]
    obtain ⟨t,tt⟩ := dn
    rw [tt]
    simpa [mul_comm] using pr.int_mul (t:ℤ) 0
  simp only [f,Nat.sub_self,Nat.sub_zero,Function.iterate_zero_apply] at q
  rw [ex E rfl,ex F eq] at q
  exact Set.ext_iff.mp q x


/- Conjugate a single cycle by a half-turn on one congruence class.
Only unopposed residues can force a common power. -/
lemma half_gauge {Ss : List (List ℕ)} {k h d : ℕ} (ph : 0 < h)
    (dh : d ∣ h) (hd : Determines Ss k)
    (unopposed : ∀ S∈Ss, ∀ n∈S, (∀ m∈S, ¬m ≡ n+h [MOD 2*h]) → d ∣ n) :
    d ∣ k := by
  let G := ZMod (2*h)
  have : NeZero (2*h) := ⟨by omega⟩
  let π := ZMod.castHom (dvd_trans dh (dvd_mul_left h 2)) (ZMod d)
  have mod' (n : ℕ) : (n:ZMod d) = 0 ↔ d ∣ n := by
    simpa only [Nat.cast_zero,Nat.modEq_zero_iff_dvd] using ZMod.natCast_eq_natCast_iff n 0 d
  have hh : (h:G)+h = 0 := by
    rw [← Nat.cast_add,show h+h=2*h by omega,ZMod.natCast_self]
  have nz : (h:G) ≠ 0 := by
    intro e
    have q := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega : h<2*h),ZMod.val_zero] at q
    omega
  let a := fun x : G => if π x = 0 then (h:G) else 0
  let f := fun x : G => x+a x
  have same (x) : π (f x) = π x := by
    simp only [f,a,map_add]
    split <;> simp [(mod' h).mpr dh]
  have inv (x) : f (f x) = x := by
    change f x + (if π (f x) = 0 then (h:G) else 0) = x
    rw [same]
    dsimp only [f,a]
    split <;> simp [add_assoc,hh]
  let make : (G → G) → SetRel G G := fun (g : G → G) => ({z | g z.2 = g z.1 + 1} : SetRel G G)
  have pow (g : G → G) (ig : ∀ x, g (g x) = x) (x y : G) (n : ℕ) :
      x ∈ (SetRel.preimage (make g))^[n] {y} ↔ g y = g x + n := by
    induction n generalizing x with
    | zero =>
      change x = y ↔ _
      simp only [Nat.cast_zero,add_zero]
      exact ⟨fun e => congrArg g e.symm,fun e => by simpa only [ig] using congrArg g e.symm⟩
    | succ n ih =>
      rw [unroll_one,Nat.cast_succ]
      constructor
      · rintro ⟨z,ez,t⟩
        rw [ih] at t
        change g z = g x + 1 at ez
        rw [t,ez]
        abel
      intro e
      refine ⟨g (g x+1),ig _,(ih _).mpr ?_⟩
      rw [ig,e]
      abel
  have preserve (S) (hS : S ∈ Ss) (x y : G) (q : ∃ n∈S, y = x+n) :
      ∃ m∈S, f y = f x+m := by
    obtain ⟨n,hn,e⟩ := q
    by_cases eq : a y = a x
    · refine ⟨n,hn,?_⟩
      dsimp only [f]
      rw [eq,e]
      abel
    have nd : ¬ d ∣ n := by
      intro dn
      apply eq
      simp [a,e,(mod' _).mpr dn]
    obtain ⟨m,hm,em⟩ : ∃ m∈S, m ≡ n+h [MOD 2*h] := by
      by_contra! fail
      exact nd (unopposed S hS n hn fail)
    have sum : a y = a x+h := by
      dsimp only [a] at eq ⊢
      split_ifs at eq ⊢ <;> first | contradiction | simp [hh]
    refine ⟨m,hm,?_⟩
    dsimp only [f]
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr em,Nat.cast_add,sum,e]
    abel
  by_contra nd
  apply neg_on_finite (make id) (make f) (0:G) (k:G) _ _ _ hd
  · intro S hS x y
    simp only [pow id (fun _ => rfl),pow f inv,id_eq]
    refine ⟨preserve S hS x y,fun e => ?_⟩
    simpa only [inv] using preserve S hS (f x) (f y) e
  · simp [pow id (fun _ => rfl)]
  · rw [pow f inv]
    have ne := (mod' _).not.mpr nd
    simp [f,a,ne,nz]


lemma strip_seed {X : Type} {Ss : List (List ℕ)} {h a r : ℕ}
    (sg : ∃ S∈Ss, h∈S ∧ ∀ n∈S, n=h)
    (pa : 0 < a) (ar : a ≤ r+1)
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y})) :
    let C := fun b => ∃ S∈Ss, b∈S ∧ ∀ l∈S, l=b ∨ l=b+h
    C a → (∀ d : ℕ, 0 < d → d ∣ a → (∀ b, C b → a+b ≤ r+1 → d ∣ b) → d = 1) →
    ∀ n, r ≤ n → ∀ x y, (x ∈ (R true).preimage^[n] {y} ∨
      x ∈ (R true).preimage^[n+h] {y}) ↔
      (x ∈ (R false).preimage^[n] {y} ∨ x ∈ (R false).preimage^[n+h] {y}) := by
  intro C seed gcd n le
  have pow (l) (hl : ∃ S∈Ss, l∈S ∧ ∀ n∈S, n=l) :
      (R true).preimage^[l] = (R false).preimage^[l] :=
    set_power_eq _ _ l (fun x y =>
      ⟨singleton_swap R hv hl _ _ _ (dvd_refl l) x y,
       singleton_swap R hv hl _ _ _ (dvd_refl l) x y⟩)
  apply strip_spread _ _ (pow h sg) C pa seed (by omega)
  · intro d pd da dvd
    rw [gcd d pd da (fun b cb hb => dvd b cb (by omega))]
    exact one_dvd _
  intro i ci A
  obtain ⟨S,hS,hi,all⟩ := ci
  by_cases more : i+h∈S
  · exact pair_on_set _ _ hv ⟨S,hS,hi,more,all⟩ _
  have eq := pow i ⟨S,hS,hi,fun l hl => (all l hl).resolve_right (fun e => more (e ▸ hl))⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,eq,pow h sg]

lemma lift_residue {n m h : ℕ} (e : n ≡ m [MOD h]) (ne : ¬m ≡ n+h [MOD 2*h]) :
    n ≡ m [MOD 2*h] := by
  rw [Nat.modEq_iff_dvd] at *
  obtain ⟨t,et⟩ := e
  rcases Int.even_or_odd t with ⟨a,rfl⟩|⟨a,rfl⟩
  · refine ⟨a,?_⟩
    rw [et]
    push_cast
    ring
  exfalso
  apply ne
  refine ⟨-a,?_⟩
  push_cast
  linear_combination -et


/- A linear cutoff when a fixed gap h is visible and the short
pair bases generate the unit ideal. Only a test on divisors of h
remains. Opposed residues need not belong to short views. -/
lemma strip_iff {Ss : List (List ℕ)} {k h r a : ℕ}
    (ph : 0<h) (room : 2*r+2*h ≤ k) (hr : h ∣ k-r)
    (sg : ∃ S∈Ss, h∈S ∧ ∀ n∈S, n=h)
    (pa : 0<a) (ar : a ≤ r+1) :
    let C := fun b => ∃ S∈Ss, b∈S ∧ ∀ l∈S, l=b ∨ l=b+h
    C a → (∀ d : ℕ, 0 < d → d ∣ a → (∀ b, C b → a+b ≤ r+1 → d ∣ b) → d = 1) →
    (∀ S∈Ss, ∀ n∈S, (∀ m∈S, ¬m ≡ n+h [MOD 2*h]) →
      ∀ m∈S, 2*r+2*h+m ≤ k+1 ∧ n ≡ m [MOD h]) →
    (Determines Ss k ↔ ∀ d : ℕ, 0<d → d ∣ h →
      (∀ S∈Ss, ∀ n∈S, (∀ m∈S, ¬m ≡ n+h [MOD 2*h]) → d ∣ n) → d ∣ k) := by
  intro C seed gcd mono
  refine ⟨fun hd d _ dh => half_gauge ph dh hd,?_⟩
  intro test
  by_contra hn
  obtain ⟨m,E,s,t,hv,ht,hf⟩ := finite_failure hn
  let R : Bool → SetRel (Fin m) (Fin m) := fun d => {z | E d z.1 z.2}
  have path (d : Bool) (n : ℕ) (x y : Fin m) :
      x ∈ (R d).preimage^[n] {y} ↔ Walk (E d) n x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll_one, Walk]
      exact exists_congr fun z => and_congr_right fun _ => ih z
  have hv' (S : List ℕ) (hS : S ∈ Ss) (x y : Fin m) :
      (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}) := by
    simp only [path]
    exact hv S hS x y
  obtain ⟨d,pd,dh,fail,must⟩ := strip_div ph room hr sg R hv'
    (fun j le _ => strip_seed sg pa ar R hv' seed gcd j le)
    s t ((path _ _ _ _).mpr ht) (fun e => hf ((path _ _ _ _).mp e))
  apply fail
  apply test d pd dh
  intro S hS n hn miss
  apply must S hS n hn
  intro l hl
  obtain ⟨le,e⟩ := mono S hS n hn miss l hl
  exact ⟨le,lift_residue e (miss l hl)⟩

lemma anchor_iff {Ss : List (List ℕ)} {k h : ℕ} (ph : 0<h)
    (sg : ∃ S∈Ss, h∈S ∧ ∀ n∈S, n=h)
    (seed : ∃ S∈Ss, 1∈S ∧ ∀ l∈S, l=1 ∨ l=1+h)
    (mono : ∀ S∈Ss, ∀ n∈S, (∀ m∈S, ¬m ≡ n+h [MOD 2*h]) →
      ∀ m∈S, 4*h+m ≤ k+3 ∧ n ≡ m [MOD h]) :
    Determines Ss k ↔ ∀ d : ℕ, 0<d → d ∣ h →
      (∀ S∈Ss, ∀ n∈S, (∀ m∈S, ¬m ≡ n+h [MOD 2*h]) → d ∣ n) → d ∣ k := by
  have long : 4*h+1 ≤ k+3 := by
    obtain ⟨S,hS,hh,eq⟩ := sg
    have ne (m) (hm : m∈S) : ¬m ≡ h+h [MOD 2*h] := by
      rw [eq m hm,show h+h=2*h by omega]
      simp [Nat.ModEq,Nat.mod_eq_of_lt (by omega : h<2*h),ph.ne']
    have := (mono _ hS h hh ne h hh).1
    omega
  have rem := Nat.mod_lt k ph
  refine strip_iff (r:=k%h) ph (by omega) ?_ sg (a:=1) Nat.one_pos (by omega)
    seed (fun _ _ e _ => Nat.eq_one_of_dvd_one e) ?_
  · exact (Nat.modEq_iff_dvd' (Nat.mod_le _ _)).mp (by simp [Nat.ModEq])
  intro S hS l hl miss m hm
  have e := mono _ hS _ hl miss _ hm
  exact ⟨by omega,e.2⟩


lemma strip_gap {X : Type} {Ss : List (List ℕ)} {k : ℕ}
    (hp : ∀ S∈Ss, ∀ n∈S, 1≤n) (hd : Determines Ss k)
    (R : Bool → SetRel X X)
    (hv : ∀ S ∈ Ss, ∀ x y, (∃ n ∈ S, x ∈ (R true).preimage^[n] {y}) ↔
      (∃ n ∈ S, x ∈ (R false).preimage^[n] {y}))
    (s t : X) (yes : s ∈ (R true).preimage^[k] {t}) (no : s ∉ (R false).preimage^[k] {t}) :
    ∀ h, (∃ S∈Ss, h∈S ∧ ∀ n∈S, n=h) →
      (∃ S∈Ss, 1∈S ∧ ∀ n∈S, n=1 ∨ n=1+h) →
      ∃ S∈Ss, ∃ n∈S, (∀ m∈S, m%(2*h)≠(n+h)%(2*h)) ∧
        ∃ m∈S, k+3<4*h+m ∨ n%h≠m%h := by
  intro h sg seed
  have ph : 0<h := by
    obtain ⟨S,hS,hh,_⟩ := sg
    exact hp _ hS h hh
  by_contra! gap
  have mono (S) (hS : S∈Ss) (n) (hn : n∈S)
      (miss : ∀ m∈S, ¬m ≡ n+h [MOD 2*h]) :
      ∀ m∈S, 4*h+m ≤ k+3 ∧ n ≡ m [MOD h] := gap S hS n hn miss
  have len : 2*(k%h)+2*h ≤ k := by
    obtain ⟨S,hS,hh,eq⟩ := sg
    have ne (m) (hm : m∈S) : ¬m ≡ h+h [MOD 2*h] := by
      rw [eq m hm,show h+h=2*h by omega]
      simp [Nat.ModEq,Nat.mod_eq_of_lt (by omega : h<2*h),ph.ne']
    have := (mono _ hS h hh ne h hh).1
    have := Nat.mod_lt k ph
    omega
  have rem : h ∣ k-k%h :=
    (Nat.modEq_iff_dvd' (Nat.mod_le _ _)).mp (by simp [Nat.ModEq])
  obtain ⟨d,pd,dh,fail,must⟩ := strip_div ph len rem sg R hv
    (fun j le _ => strip_seed sg Nat.one_pos (by omega : 1≤k%h+1) R hv seed
      (fun _ _ e _ => Nat.eq_one_of_dvd_one e) j le) s t yes no
  apply fail
  apply (anchor_iff ph sg seed mono).mp hd d pd dh
  intro S hS n hn miss
  apply must S hS n hn
  intro m hm
  have := Nat.mod_lt k ph
  obtain ⟨le,e⟩ := mono S hS n hn miss m hm
  exact ⟨by omega,lift_residue e (miss m hm)⟩

end OMA.R_path_query_determinacy_union_views_R1

open OMA.R_path_query_determinacy_union_views_R1

theorem OMA.solution : OMA.R_path_query_determinacy_union_views_R1.H1 := by
  unfold H1
  intro sep one
  obtain ⟨D,recD,props⟩ := primrec_divisor
  refine ⟨D,recD,?_⟩
  intro all pos
  obtain ⟨zero,div,crit⟩ := props all pos
  constructor
  · rw [zero]
    exact not_congr ⟨fun ⟨S,hS,c,hs,eq⟩ => ⟨c,S,hS,hs,eq⟩,
      fun ⟨c,S,hS,hs,eq⟩ => ⟨S,hS,c,hs,eq⟩⟩
  intro k hk
  refine ⟨div k,?_,?_⟩
  · intro c m hc hm big
    have iff' := crit c m hc hm k big
    refine ⟨iff'.symm,?_,?_⟩
    · rintro dvd ⟨R,hv,yes,no⟩
      obtain ⟨S,hS,hs,eq⟩ := hc
      exact polynomial_transfer (pos S hS c hs) (hm S hS c hs) ⟨S,hS,hs,eq⟩
        (fun U hU l hl => ⟨pos U hU l hl,hm U hU l hl⟩) big (iff'.mpr dvd) R 0 1 hv yes no
    intro nd
    obtain ⟨N,le,E,x,y,hv,he,hf⟩ := numbered_failure
      (small_witness hk pos (.inr ⟨c,m,hc,hm,big⟩) (fun h => nd (iff'.mp h)))
    exact ⟨N,le,E true,E false,x,y,hv,he,hf⟩
  intro det h
  obtain ⟨R₀, hv₀, ht₀, hf₀⟩ := h
  have ns : ∀ S ∈ all, k ∈ S → ∃ l ∈ S, l ≠ k := by
    intro S hS hs
    by_contra! hno
    obtain ⟨l,hl,hw⟩ := (hv₀ S hS 0 1).1 ⟨k,hs,ht₀⟩
    rw [hno l hl] at hw
    exact hf₀ hw
  obtain ⟨Ss,sub,hd,slim⟩ := minimal_family pos hk ns det
  have hp : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n := fun S hS => pos S (sub hS)
  have bounds : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n < k := fun S hS n hn =>
    ⟨hp S hS n hn,(slim _ hS _ hn).1⟩
  have sing := needs_singleton hp hk hd
  obtain ⟨T, ⟨v, t, f⟩, long⟩ := dense_witness hp hk
    ⟨R₀, fun S hS => hv₀ S (sub hS), ht₀, hf₀⟩
  have cut := cut_by_singletons T v t f
  obtain ⟨six,miss,sq⟩ := strict_limits bounds hk hd T v t f
  have big : 5 ≤ k := by omega
  have parity := fun h => (sq h).1
  have unpaired := fun h => (sq h).2.1
  have wall := fun odd => phase_barrier hp (k := k) odd hd
  have bd : ∀ S ∈ Ss, ∀ n ∈ S, 1 ≤ n ∧ n ≤ k :=
    fun S hS n hn => ⟨hp _ hS _ hn,(bounds _ hS _ hn).2.le⟩
  obtain ⟨p,hp',lo,hmin,small⟩ := active_width bd hk hd T 0 1 v t f
  have size : ∀ S ∈ Ss, ∀ a ∈ S, a < k ∧ ((∀ r ∈ S, r = a) ∨ (p ≤ a ∧ a+p ≤ k)) := by
    intro S hS a ha
    obtain ⟨h,one | ⟨U,hU,b,hb,c,hc,ne,le⟩⟩ := slim _ hS _ ha
    · exact ⟨h,Or.inl one⟩
    · by_cases h' : a < p
      · exact ⟨h,Or.inl (lo _ hS _ ha h')⟩
      have : p ≤ b := le_of_not_gt fun h => ne (lo _ hU _ hb h c hc).symm
      exact ⟨h,Or.inr ⟨by omega,by omega⟩⟩
  refine ⟨Ss,sub,hd,p,hp',six,fun S hS a ha => ⟨hp S hS a ha,size S hS a ha⟩,
    hmin,small,?_,?_,miss,?_,strip_gap hp hd T v 0 1 t f,
    fun _ _ ph dh => half_gauge ph dh hd,T,⟨v,t,f⟩,long⟩
  · obtain ⟨S,hS,c,hc,_,eq⟩ := sing
    exact ⟨c,S,hS,hc,eq⟩
  · obtain ⟨g,ne,moves⟩ := cut
    refine ⟨g,ne,?_⟩
    rintro c ⟨S,hS,hc,eq⟩
    exact moves S hS c hc eq
  intro h2 B I
  have odd := parity h2
  refine ⟨odd,unpaired h2,?_⟩
  intro span
  exact f (connected_forces bounds odd big T v h2 (wall odd) span 0 1 t)
