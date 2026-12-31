import OMAStatements.S_mo_466606_c2

namespace OMA.P_mo_466606_c2

open FirstOrder OMA.S_mo_466606_c2

universe u

variable {M : Type u} {E : M → M → Prop}

/-- Definability with parameters of a predicate in `n` variables. -/
def Df (E : M → M → Prop) {n : ℕ} (P : (Fin n → M) → Prop) : Prop :=
  let _ := setStructure E; (Set.univ : Set M).Definable setLang {v | P v}

/-- Terms: variables and parameters. -/
def Tm (E : M → M → Prop) {n : ℕ} (t : (Fin n → M) → M) : Prop :=
  let _ := setStructure E; (Set.univ : Set M).TermDefinable setLang t

theorem Tm.var {n : ℕ} (i : Fin n) : Tm E (fun v => v i) := ⟨.var i, rfl⟩
theorem Tm.const {n : ℕ} (c : M) : Tm E (fun _ : Fin n → M => c) := by
  let _ := setStructure E
  exact ⟨(setLang.con (⟨c, trivial⟩ : (Set.univ : Set M))).term, by funext; simp⟩

section
variable {n : ℕ} {P Q : (Fin n → M) → Prop} {s t : (Fin n → M) → M}

theorem Df.and (hP : Df E P) (hQ : Df E Q) : Df E (fun v => P v ∧ Q v) := by
  let _ := setStructure E; exact hP.inter hQ
theorem Df.or (hP : Df E P) (hQ : Df E Q) : Df E (fun v => P v ∨ Q v) := by
  let _ := setStructure E; exact hP.union hQ
theorem Df.not (hP : Df E P) : Df E (fun v => ¬ P v) := by
  let _ := setStructure E; exact hP.compl
theorem Df.congr (hP : Df E P) (h : ∀ v, P v ↔ Q v) : Df E Q :=
  (funext fun v => propext (h v)) ▸ hP
theorem Df.imp (hP : Df E P) (hQ : Df E Q) : Df E (fun v => P v → Q v) :=
  (hP.not.or hQ).congr fun v => by tauto
theorem Df.iff (hP : Df E P) (hQ : Df E Q) : Df E (fun v => P v ↔ Q v) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun v => by tauto
theorem Df.ex {P : (Fin n → M) → M → Prop}
    (hP : Df E (fun w : Fin (n + 1) → M => P (fun i => w i.succ) (w 0))) :
    Df E (fun v => ∃ a, P v a) := by
  let _ := setStructure E
  exact Df.congr (Set.Definable.image_comp hP Fin.succ) fun v =>
    ⟨fun ⟨w, hw, h⟩ => h ▸ ⟨w 0, hw⟩, fun ⟨a, ha⟩ => ⟨Fin.cons a v, ha, rfl⟩⟩
theorem Df.all {P : (Fin n → M) → M → Prop}
    (hP : Df E (fun w : Fin (n + 1) → M => P (fun i => w i.succ) (w 0))) :
    Df E (fun v => ∀ a, P v a) :=
  (Df.ex (P := fun v a => ¬ P v a) hP.not).not.congr fun _ => not_exists_not

theorem Df.eq (hs : Tm E s) (ht : Tm E t) : Df E (fun v => s v = t v) := by
  let _ := setStructure E
  obtain ⟨σ, rfl⟩ := hs
  obtain ⟨τ, rfl⟩ := ht
  exact ⟨σ.equal τ, by ext; simp⟩
theorem Df.mem (hs : Tm E s) (ht : Tm E t) : Df E (fun v => E (s v) (t v)) := by
  let _ := setStructure E
  obtain ⟨σ, rfl⟩ := hs
  obtain ⟨τ, rfl⟩ := ht
  exact ⟨Language.Relations.formula₂ (Sum.inl MemRel.mem) σ τ,
    by ext; exact Iff.symm Language.Formula.realize_rel₂⟩
end

/-- An approximation to the hierarchy. -/
def Approx (E : M → M → Prop) (f : M) : Prop :=
  (∀ p, E p f → ∃ a b, IsOPair E p a b) ∧
  (∀ a v, Maps E f a v → IsOrdinal E a ∧ ∀ b, E b a → ∃ w, Maps E f b w) ∧
  ∀ a v, Maps E f a v → ∀ x, E x v ↔ ∃ b w, E b a ∧ Maps E f b w ∧ Sub E x w

section
variable (hM : IsMK E)
include hM

theorem comp (P : M → Prop) (hP : Df E (fun v : Fin 1 → M => P (v 0)) := by
      apply_rules (maxDepth := 999) [Tm.var, Tm.const, Df.mem, Df.eq, Df.and, Df.or, Df.not,
        Df.imp, Df.iff, Df.ex, Df.all]) :
    ∃ c, ∀ x, E x c ↔ IsSet E x ∧ P x := hM.classification {x | P x} hP

theorem induct (P : M → Prop) (h : ∀ x, IsSet E x → (∀ y, E y x → P y) → P x)
    (hc : ∃ c, ∀ x, E x c ↔ IsSet E x ∧ ¬ P x := by exact comp hM _) :
    ∀ x, IsSet E x → P x := by
  intro x hx
  by_contra hn
  obtain ⟨c, hc⟩ := hc
  obtain ⟨y, hy, hy'⟩ := hM.regularity c ⟨x, (hc x).2 ⟨hx, hn⟩⟩
  have h1 := (hc y).1 hy
  exact h1.2 (h y h1.1 fun z hz => by_contra fun h2 => hy' z ⟨(hc z).2 ⟨⟨y, hz⟩, h2⟩, hz⟩)

theorem set_of_sub {x z : M} (hx : IsSet E x) (h : Sub E z x) : IsSet E z := by
  obtain ⟨y, _, hy⟩ := hM.subsets x hx
  exact ⟨y, hy z h⟩

theorem power {x : M} (hx : IsSet E x) : ∃ y, IsSet E y ∧ ∀ z, E z y ↔ Sub E z x := by
  obtain ⟨y, hy, h⟩ := hM.subsets x hx
  obtain ⟨c, hc⟩ := comp hM (fun z => Sub E z x)
  exact ⟨c, set_of_sub hM hy fun z hz => h z ((hc z).1 hz).2,
    fun z => ⟨fun hz => ((hc z).1 hz).2, fun hz => (hc z).2 ⟨set_of_sub hM hx hz, hz⟩⟩⟩

theorem sUnion {x : M} (hx : IsSet E x) :
    ∃ z, IsSet E z ∧ ∀ u, E u z ↔ ∃ y, E y x ∧ E u y := by
  obtain ⟨c, hc⟩ := comp hM (fun u => ∃ y, E y x ∧ E u y)
  have h : ∀ u, E u c ↔ ∃ y, E y x ∧ E u y := fun u =>
    ⟨fun h => ((hc u).1 h).2, fun h => (hc u).2 ⟨⟨h.choose, h.choose_spec.2⟩, h⟩⟩
  exact ⟨c, hM.amalgamation x c hx h, h⟩

theorem singleton {a : M} (ha : IsSet E a) : ∃ s, IsSet E s ∧ ∀ u, E u s ↔ u = a := by
  obtain ⟨y, hy, h⟩ := power hM ha
  obtain ⟨c, hc⟩ := comp hM (fun z => z = a)
  refine ⟨c, set_of_sub hM hy fun z hz => ?_, fun u => ⟨fun h => ((hc u).1 h).2, ?_⟩⟩
  · obtain rfl := ((hc z).1 hz).2
    exact (h _).2 fun _ h => h
  · rintro rfl; exact (hc _).2 ⟨ha, rfl⟩

theorem insert {x a : M} (hx : IsSet E x) (ha : IsSet E a) :
    ∃ s, IsSet E s ∧ ∀ u, E u s ↔ E u x ∨ u = a := by
  obtain ⟨t, ht, h⟩ := singleton hM ha
  obtain ⟨c, hc⟩ := comp hM (fun z => E z x ∨ E z t)
  have h' : ∀ u, E u c ↔ E u x ∨ E u t := fun u =>
    ⟨fun h => ((hc u).1 h).2, fun h => (hc u).2 ⟨h.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩), h⟩⟩
  exact ⟨c, hM.union x t c hx ht h', fun u => by rw [h', h]⟩

theorem upair {a b : M} (ha : IsSet E a) (hb : IsSet E b) :
    ∃ p, IsSet E p ∧ IsUPair E p a b := by
  obtain ⟨t, ht, h⟩ := singleton hM ha
  obtain ⟨s, hs, h'⟩ := insert hM ht hb
  exact ⟨s, hs, fun z => by rw [h', h]⟩

omit hM in
theorem upair_inj {p a b c d : M} (h : IsUPair E p a b) (h' : IsUPair E p c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Set.pair_eq_pair_iff.1 (Set.ext fun z => (h z).symm.trans (h' z))

theorem upair_uniq {p q a b : M} (h : IsUPair E p a b) (h' : IsUPair E q a b) : p = q :=
  hM.extent _ _ fun x => by rw [h x, h' x]

theorem opair {a b : M} (ha : IsSet E a) (hb : IsSet E b) :
    ∃ p, IsSet E p ∧ IsOPair E p a b := by
  obtain ⟨s, hs, h1⟩ := upair hM ha ha
  obtain ⟨t, ht, h2⟩ := upair hM ha hb
  obtain ⟨p, hp, h3⟩ := upair hM hs ht
  exact ⟨p, hp, s, t, h1, h2, h3⟩

theorem opair_uniq {p q a b : M} (h : IsOPair E p a b) (h' : IsOPair E q a b) : p = q := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  obtain ⟨s', t', h1', h2', h3'⟩ := h'
  obtain rfl := upair_uniq hM h1 h1'
  obtain rfl := upair_uniq hM h2 h2'
  exact upair_uniq hM h3 h3'

omit hM in
theorem opair_inj {p a b c d : M} (h : IsOPair E p a b) (h' : IsOPair E p c d) :
    a = c ∧ b = d := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  obtain ⟨s', t', h1', h2', h3'⟩ := h'
  rcases upair_inj h3 h3' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind [→ upair_inj]

omit hM in
theorem opair_set {p a b : M} (h : IsOPair E p a b) : IsSet E a ∧ IsSet E b := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  exact ⟨⟨t, (h2 a).2 (Or.inl rfl)⟩, ⟨t, (h2 b).2 (Or.inr rfl)⟩⟩

omit hM in
theorem maps_set {f a b : M} (h : Maps E f a b) : IsSet E a ∧ IsSet E b := by
  obtain ⟨p, hp, _⟩ := h
  exact opair_set hp

theorem mkfun (R : M → M → Prop)
    (hc : ∃ f, ∀ p, E p f ↔ IsSet E p ∧ ∃ a b, IsOPair E p a b ∧ R a b := by exact comp hM _) :
    ∃ f, (∀ p, E p f → ∃ a b, IsOPair E p a b) ∧
      ∀ a b, Maps E f a b ↔ IsSet E a ∧ IsSet E b ∧ R a b := by
  obtain ⟨f, hf⟩ := hc
  refine ⟨f, fun p hp => ?_, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨-, a, b, h, -⟩ := (hf p).1 hp
    exact ⟨a, b, h⟩
  · rintro ⟨p, hp, hpf⟩
    obtain ⟨-, a', b', h, h'⟩ := (hf p).1 hpf
    obtain ⟨rfl, rfl⟩ := opair_inj hp h
    exact ⟨(opair_set hp).1, (opair_set hp).2, h'⟩
  · rintro ⟨ha, hb, h⟩
    obtain ⟨p, hp, hp'⟩ := opair hM ha hb
    exact ⟨p, hp', (hf p).2 ⟨hp, a, b, hp', h⟩⟩

theorem repl {x : M} (hx : IsSet E x) (R : M → M → Prop)
    (hf : ∀ a b c, E a x → R a b → R a c → b = c)
    (hc : ∃ f, ∀ p, E p f ↔ IsSet E p ∧ ∃ a b, IsOPair E p a b ∧ E a x ∧ R a b := by
      exact comp hM _) :
    ∃ r, IsSet E r ∧ ∀ b, E b r ↔ IsSet E b ∧ ∃ a, E a x ∧ R a b := by
  obtain ⟨f, h1, h2⟩ := mkfun hM (fun a b => E a x ∧ R a b) hc
  obtain ⟨d, hd⟩ := comp hM (fun a => ∃ b, Maps E f a b)
  obtain ⟨r, hr⟩ := comp hM (fun b => ∃ a, Maps E f a b)
  refine ⟨r, hM.substitution f d r ⟨h1, fun a b c hb hc => ?_⟩ ?_ ?_ ?_, fun b => ?_⟩
  · have hb := ((h2 a b).1 hb).2.2
    have hc := ((h2 a c).1 hc).2.2
    exact hf a b c hb.1 hb.2 hc.2
  · exact fun a => ⟨fun h => ((hd a).1 h).2,
      fun h => (hd a).2 ⟨(maps_set h.choose_spec).1, h⟩⟩
  · exact fun a => ⟨fun h => ((hr a).1 h).2,
      fun h => (hr a).2 ⟨(maps_set h.choose_spec).2, h⟩⟩
  · refine set_of_sub hM hx fun a ha => ?_
    obtain ⟨-, b, hb⟩ := (hd a).1 ha
    exact ((h2 a b).1 hb).2.2.1
  · rw [hr]
    constructor
    · rintro ⟨hb, a, ha⟩
      exact ⟨hb, a, ((h2 a b).1 ha).2.2⟩
    · rintro ⟨hb, a, ha⟩
      exact ⟨hb, a, (h2 a b).2 ⟨⟨x, ha.1⟩, hb, ha⟩⟩

theorem irrefl (x : M) : ¬ E x x := fun h =>
  (induct hM (fun x => ¬ E x x) (fun x _ ih hx => ih x hx hx)) x ⟨x, h⟩ h

theorem no2 (x y : M) (h : E x y) : ¬ E y x :=
  (induct hM (fun x => ∀ y, E x y → ¬ E y x)
    (fun x _ ih y hxy hyx => ih y hyx x hyx hxy)) x ⟨y, h⟩ y h

theorem no3 (x y z : M) (h : E x y) (h' : E y z) : ¬ E z x :=
  (induct hM (fun x => ∀ y z, E x y → E y z → ¬ E z x)
    (fun x _ ih y z hxy hyz hzx => ih z hzx x y hzx hxy hyz)) x ⟨y, h⟩ y z h h'

theorem ord_mem {a b : M} (ha : IsOrdinal E a) (hb : E b a) : IsOrdinal E b := by
  refine ⟨fun c hc d hd => ?_, fun x y hx hy => ha.2 x y (ha.1 b hb x hx) (ha.1 b hb y hy)⟩
  have h1 := ha.1 b hb c hc
  rcases ha.2 d b (ha.1 c h1 d hd) hb with h | h | h
  · exact h
  · subst h; exact absurd hd (no2 hM _ _ hc)
  · exact absurd h (no3 hM _ _ _ hd hc)

theorem trich {a b : M} (sa : IsSet E a) (sb : IsSet E b) (ha : IsOrdinal E a)
    (hb : IsOrdinal E b) : E a b ∨ a = b ∨ E b a := by
  refine (induct hM (fun a => ∀ b, IsSet E b → IsOrdinal E a → IsOrdinal E b →
    E a b ∨ a = b ∨ E b a) ?_) a sa b sb ha hb
  intro a sa iha b sb ha hb
  refine (induct hM (fun b => IsOrdinal E b → E a b ∨ a = b ∨ E b a) ?_) b sb hb
  intro b sb ihb hb
  by_contra hn
  push Not at hn
  apply hn.2.1
  apply hM.extent
  intro c
  constructor
  · intro hc
    rcases iha c hc b sb (ord_mem hM ha hc) hb with h | h | h
    · exact h
    · exact absurd (h ▸ hc) hn.2.2
    · exact absurd (ha.1 c hc b h) hn.2.2
  · intro hc
    rcases ihb c hc (ord_mem hM hb hc) with h | h | h
    · exact absurd (hb.1 c hc a h) hn.1
    · exact absurd (h ▸ hc) hn.1
    · exact h

theorem ord_of {a : M} (h1 : ∀ x, E x a → Sub E x a) (h2 : ∀ x, E x a → IsOrdinal E x) :
    IsOrdinal E a :=
  ⟨h1, fun x y hx hy => trich hM ⟨_, hx⟩ ⟨_, hy⟩ (h2 x hx) (h2 y hy)⟩

theorem approx_uniq {f g : M} (hf : Approx E f) (hg : Approx E g) {a v w : M}
    (h : Maps E f a v) (h' : Maps E g a w) : v = w := by
  refine (induct hM (fun a => ∀ v w, Maps E f a v → Maps E g a w → v = w) ?_)
    a (maps_set h).1 v w h h'
  intro a _ ih v w h h'
  apply hM.extent
  intro x
  rw [hf.2.2 a v h, hg.2.2 a w h']
  constructor
  · rintro ⟨b, z, hb, hz, hx⟩
    obtain ⟨z', hz'⟩ := (hg.2.1 a w h').2 b hb
    exact ⟨b, z', hb, hz', ih b hb z z' hz hz' ▸ hx⟩
  · rintro ⟨b, z, hb, hz, hx⟩
    obtain ⟨z', hz'⟩ := (hf.2.1 a v h).2 b hb
    exact ⟨b, z', hb, hz', (ih b hb z' z hz' hz).symm ▸ hx⟩

theorem approx_of_hier {F : M} (h : IsHierarchy E F) : Approx E F := by
  refine ⟨h.1.1, fun a v hv => ?_, h.2.2⟩
  have h1 := (h.2.1 a).1 ⟨v, hv⟩
  exact ⟨h1.2, fun b hb => (h.2.1 b).2 ⟨⟨_, hb⟩, ord_mem hM h1.2 hb⟩⟩

theorem exists_hier : ∃ F, IsHierarchy E F := by
  obtain ⟨F, hF1, hF⟩ := mkfun hM (fun a v => ∃ f, Approx E f ∧ Maps E f a v)
  have hF : ∀ a v, Maps E F a v ↔ ∃ f, Approx E f ∧ Maps E f a v := fun a v =>
    ⟨fun h => ((hF a v).1 h).2.2, fun ⟨f, h, h'⟩ =>
      (hF a v).2 ⟨(maps_set h').1, (maps_set h').2, f, h, h'⟩⟩
  have hA : Approx E F := by
    refine ⟨hF1, fun a v h => ?_, fun a v h x => ?_⟩
    · obtain ⟨f, hf, h⟩ := (hF a v).1 h
      refine ⟨(hf.2.1 a v h).1, fun b hb => ?_⟩
      obtain ⟨w, hw⟩ := (hf.2.1 a v h).2 b hb
      exact ⟨w, (hF b w).2 ⟨f, hf, hw⟩⟩
    · obtain ⟨f, hf, h⟩ := (hF a v).1 h
      rw [hf.2.2 a v h]
      constructor
      · rintro ⟨b, w, hb, hw, hx⟩
        exact ⟨b, w, hb, (hF b w).2 ⟨f, hf, hw⟩, hx⟩
      · rintro ⟨b, w, hb, hw, hx⟩
        obtain ⟨g, hg, hw⟩ := (hF b w).1 hw
        obtain ⟨w', hw'⟩ := (hf.2.1 a v h).2 b hb
        exact ⟨b, w', hb, hw', approx_uniq hM hg hf hw hw' ▸ hx⟩
  have tot : ∀ a, IsSet E a → IsOrdinal E a → ∃ v, Maps E F a v := by
    refine induct hM (fun a => IsOrdinal E a → ∃ v, Maps E F a v) ?_
    intro a sa ih ha
    by_contra hn
    obtain ⟨r, sr, hr⟩ := repl hM sa (fun b q => ∃ w, Maps E F b w ∧ ∀ z, E z q ↔ Sub E z w) (by
        rintro b q q' _ ⟨w, hw, h⟩ ⟨w', hw', h'⟩
        obtain rfl := approx_uniq hM hA hA hw hw'
        exact hM.extent _ _ fun z => by rw [h, h'])
    obtain ⟨v, sv, hv⟩ := sUnion hM sr
    have hv' : ∀ x, E x v ↔ ∃ b w, E b a ∧ Maps E F b w ∧ Sub E x w := by
      intro x
      rw [hv]
      constructor
      · rintro ⟨q, hq, hx⟩
        obtain ⟨-, b, hb, w, hw, h⟩ := (hr q).1 hq
        exact ⟨b, w, hb, hw, (h x).1 hx⟩
      · rintro ⟨b, w, hb, hw, hx⟩
        obtain ⟨q, sq, hq⟩ := power hM (maps_set hw).2
        exact ⟨q, (hr q).2 ⟨sq, b, hb, w, hw, hq⟩, (hq x).2 hx⟩
    obtain ⟨g, hg1, hg⟩ := mkfun hM (fun b y => Maps E F b y ∨ (b = a ∧ y = v))
    have hg : ∀ b y, Maps E g b y ↔ Maps E F b y ∨ (b = a ∧ y = v) := by
      intro b y
      rw [hg]
      constructor
      · exact fun h => h.2.2
      · rintro (h | ⟨rfl, rfl⟩)
        · exact ⟨(maps_set h).1, (maps_set h).2, Or.inl h⟩
        · exact ⟨sa, sv, Or.inr ⟨rfl, rfl⟩⟩
    have key : ∀ x b, (b = a ∨ ∃ y, Maps E F b y) →
        ((∃ c w, E c b ∧ Maps E F c w ∧ Sub E x w) ↔
          ∃ c w, E c b ∧ Maps E g c w ∧ Sub E x w) := by
      intro x b hb
      constructor
      · rintro ⟨c, w, h1, h2, h3⟩
        exact ⟨c, w, h1, (hg c w).2 (Or.inl h2), h3⟩
      · rintro ⟨c, w, h1, h2, h3⟩
        rcases (hg c w).1 h2 with h2 | ⟨rfl, rfl⟩
        · exact ⟨c, w, h1, h2, h3⟩
        · rcases hb with rfl | ⟨y, hy⟩
          · exact absurd h1 (irrefl hM _)
          · exact absurd ((hA.2.1 b y hy).2 c h1) hn
    have hG : Approx E g := by
      refine ⟨hg1, fun b y h => ?_, fun b y h x => ?_⟩
      · rcases (hg b y).1 h with h | ⟨rfl, rfl⟩
        · refine ⟨(hA.2.1 b y h).1, fun c hc => ?_⟩
          obtain ⟨w, hw⟩ := (hA.2.1 b y h).2 c hc
          exact ⟨w, (hg c w).2 (Or.inl hw)⟩
        · refine ⟨ha, fun c hc => ?_⟩
          obtain ⟨w, hw⟩ := ih c hc (ord_mem hM ha hc)
          exact ⟨w, (hg c w).2 (Or.inl hw)⟩
      · rcases (hg b y).1 h with h | ⟨rfl, rfl⟩
        · rw [← key x b (Or.inr ⟨y, h⟩), hA.2.2 b y h]
        · rw [← key x b (Or.inl rfl), hv']
    exact hn ⟨v, (hF a v).2 ⟨g, hG, (hg a v).2 (Or.inr ⟨rfl, rfl⟩)⟩⟩
  exact ⟨F, ⟨hF1, fun a b c hb hc => approx_uniq hM hA hA hb hc⟩, fun a =>
    ⟨fun ⟨v, hv⟩ => ⟨(maps_set hv).1, (hA.2.1 a v hv).1⟩, fun h => tot a h.1 h.2⟩, hA.2.2⟩

theorem hier_sub {F G : M} (hF : IsHierarchy E F) (hG : IsHierarchy E G) (p : M) (hp : E p F) :
    E p G := by
  obtain ⟨a, v, hv⟩ := hF.1.1 p hp
  have h1 : Maps E F a v := ⟨p, hv, hp⟩
  obtain ⟨w, hw⟩ := (hG.2.1 a).2 ((hF.2.1 a).1 ⟨v, h1⟩)
  obtain rfl := approx_uniq hM (approx_of_hier hM hF) (approx_of_hier hM hG) h1 hw
  obtain ⟨q, hq, hq'⟩ := hw
  exact opair_uniq hM hq hv ▸ hq'

theorem hier_uniq {F G : M} (hF : IsHierarchy E F) (hG : IsHierarchy E G) : F = G :=
  hM.extent _ _ fun p => ⟨hier_sub hM hF hG p, hier_sub hM hG hF p⟩

/-- Every set occurs in a stage. -/
theorem all_ranked {F : M} (hF : IsHierarchy E F) :
    ∀ x, IsSet E x → ∃ a v, Maps E F a v ∧ E x v := by
  refine induct hM _ ?_
  intro x sx ih
  obtain ⟨A, sA, hA⟩ := repl hM sx (fun y a => IsOrdinal E a ∧ (∃ v, Maps E F a v ∧ E y v) ∧
      ∀ b, E b a → ∀ v, Maps E F b v → ¬ E y v)
    (by
      rintro y a a' _ ⟨h1, ⟨v, hv, hy⟩, h2⟩ ⟨h1', ⟨v', hv', hy'⟩, h2'⟩
      rcases trich hM (maps_set hv).1 (maps_set hv').1 h1 h1' with h | h | h
      · exact absurd hy (h2' a h v hv)
      · exact h
      · exact absurd hy' (h2 a' h v' hv'))
  obtain ⟨β, sβ, hβ⟩ := sUnion hM sA
  have oβ : IsOrdinal E β := by
    refine ord_of hM (fun c hc d hd => ?_) (fun c hc => ?_)
    · obtain ⟨a, ha, hca⟩ := (hβ c).1 hc
      obtain ⟨-, _, _, h, -⟩ := (hA a).1 ha
      exact (hβ d).2 ⟨a, ha, h.1 c hca d hd⟩
    · obtain ⟨a, ha, hca⟩ := (hβ c).1 hc
      obtain ⟨-, _, _, h, -⟩ := (hA a).1 ha
      exact ord_mem hM h hca
  obtain ⟨v, hv⟩ := (hF.2.1 β).2 ⟨sβ, oβ⟩
  have hxv : Sub E x v := by
    intro y hy
    obtain ⟨c, hc⟩ := comp hM (fun a => ∃ v, Maps E F a v ∧ E y v)
    obtain ⟨a0, v0, h0, h0'⟩ := ih y hy
    obtain ⟨a, ha, hmin⟩ := hM.regularity c ⟨a0, (hc a0).2 ⟨(maps_set h0).1, v0, h0, h0'⟩⟩
    obtain ⟨sa, w, hw, hyw⟩ := (hc a).1 ha
    have haA : E a A := (hA a).2 ⟨sa, y, hy, ((hF.2.1 a).1 ⟨w, hw⟩).2, ⟨w, hw, hyw⟩,
      fun b hb u hu hyu => hmin b ⟨(hc b).2 ⟨⟨_, hb⟩, u, hu, hyu⟩, hb⟩⟩
    obtain ⟨b, u, hb, hu, hyu⟩ := (hF.2.2 a w hw y).1 hyw
    exact (hF.2.2 β v hv y).2 ⟨b, u, (hβ b).2 ⟨a, haA, hb⟩, hu, hyu⟩
  obtain ⟨s, ss, hs⟩ := insert hM sβ sβ
  have os : IsOrdinal E s := by
    refine ord_of hM (fun c hc d hd => ?_) (fun c hc => ?_)
    · rcases (hs c).1 hc with h | rfl
      · exact (hs d).2 (Or.inl (oβ.1 c h d hd))
      · exact (hs d).2 (Or.inl hd)
    · rcases (hs c).1 hc with h | rfl
      · exact ord_mem hM oβ h
      · exact oβ
  obtain ⟨w, hw⟩ := (hF.2.1 s).2 ⟨ss, os⟩
  exact ⟨s, w, hw, (hF.2.2 s w hw x).2 ⟨β, v, (hs β).2 (Or.inr rfl), hv, hxv⟩⟩

theorem vn_iff {V : M} (h : IsVonNeumannUniverse E V) (x : M) : E x V ↔ ∃ y, E x y := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨fun hx => ⟨V, hx⟩, fun hx => (h x).2 (all_ranked hM hF x hx)⟩

end

/-- The class of members of a `ZFSet`. -/
def T (z : ZFSet.{u}) : Set ZFSet.{u} := {w | w ∈ z}
/-- Membership between classes of `ZFSet`s. -/
def Em (a c : Set ZFSet.{u}) : Prop := ∃ z, z ∈ c ∧ a = T z

theorem T_inj {a b : ZFSet.{u}} (h : T a = T b) : a = b :=
  ZFSet.ext fun z => (Set.ext_iff.1 h z)
theorem Em_T {z : ZFSet.{u}} {c : Set ZFSet.{u}} : Em (T z) c ↔ z ∈ c :=
  ⟨fun ⟨w, hw, h⟩ => T_inj h ▸ hw, fun h => ⟨z, h, rfl⟩⟩
theorem Em_TT {z w : ZFSet.{u}} : Em (T z) (T w) ↔ z ∈ w := Em_T
theorem isSet_iff {a : Set ZFSet.{u}} : IsSet Em a ↔ ∃ z, a = T z :=
  ⟨fun ⟨_, z, _, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨{z}, z, rfl, h⟩⟩
theorem all_T {c : Set ZFSet.{u}} {P : Set ZFSet.{u} → Prop} :
    (∀ x, Em x c → P x) ↔ ∀ z ∈ c, P (T z) :=
  ⟨fun h z hz => h _ ⟨z, hz, rfl⟩, fun h _ ⟨z, hz, e⟩ => e ▸ h z hz⟩
theorem upT {p a b : ZFSet.{u}} : IsUPair Em (T p) (T a) (T b) ↔ p = {a, b} := by
  constructor
  · intro h
    ext z
    have := h (T z)
    rw [Em_TT] at this
    rw [this, ZFSet.mem_pair]
    exact ⟨Or.imp T_inj T_inj, Or.imp (congrArg T) (congrArg T)⟩
  · rintro rfl z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (ZFSet.mem_pair.1 hw).imp (congrArg T) (congrArg T)
    · rintro (rfl | rfl) <;> exact Em_TT.2 (by simp)
theorem opT {p a b : ZFSet.{u}} : IsOPair Em (T p) (T a) (T b) ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s, t, h1, h2, h3⟩
    obtain ⟨s, -, rfl⟩ := (h3 s).2 (Or.inl rfl)
    obtain ⟨t, -, rfl⟩ := (h3 t).2 (Or.inr rfl)
    rw [upT] at h1 h2 h3
    subst h1 h2 h3
    simp [ZFSet.pair]
  · rintro rfl
    exact ⟨T {a, a}, T {a, b}, upT.2 rfl, upT.2 rfl, upT.2 (by simp [ZFSet.pair])⟩
theorem opSet {p a b : Set ZFSet.{u}} (h : IsOPair Em p a b) :
    (∃ x, a = T x) ∧ ∃ y, b = T y := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  obtain ⟨x, -, hx⟩ := (h2 a).2 (Or.inl rfl)
  obtain ⟨y, -, hy⟩ := (h2 b).2 (Or.inr rfl)
  exact ⟨⟨x, hx⟩, y, hy⟩
theorem mapsT {f : Set ZFSet.{u}} {a b : ZFSet.{u}} :
    Maps Em f (T a) (T b) ↔ ZFSet.pair a b ∈ f := by
  constructor
  · rintro ⟨_, h, z, hz, rfl⟩
    exact opT.1 h ▸ hz
  · exact fun h => ⟨T (ZFSet.pair a b), opT.2 rfl, Em_T.2 h⟩

/-- The classes over Mathlib's `ZFSet` satisfy all the axioms: the axioms are consistent. -/
theorem isMK_classes : IsMK (Em.{u}) where
  extent a b h := Set.ext fun z => by rw [← Em_T, h, Em_T]
  classification P _ := ⟨{z | T z ∈ P}, fun x => by
    rw [isSet_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, rfl⟩, hz⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩; exact Em_T.2 hz⟩
  subsets x hx := by
    obtain ⟨z, rfl⟩ := isSet_iff.1 hx
    refine ⟨T z.powerset, isSet_iff.2 ⟨_, rfl⟩, fun w hw => ?_⟩
    have hw' : ∀ y ∈ w, y ∈ z := fun y hy => Em_TT.1 (hw _ (Em_T.2 hy))
    refine ⟨ZFSet.sep (· ∈ w) z, ZFSet.mem_powerset.2 fun y hy => (ZFSet.mem_sep.1 hy).1, ?_⟩
    ext y
    exact ⟨fun h => ZFSet.mem_sep.2 ⟨hw' y h, h⟩, fun h => (ZFSet.mem_sep.1 h).2⟩
  union x y z hx hy h := by
    obtain ⟨x, rfl⟩ := isSet_iff.1 hx
    obtain ⟨y, rfl⟩ := isSet_iff.1 hy
    refine isSet_iff.2 ⟨x ∪ y, Set.ext fun w => ?_⟩
    rw [← Em_T, h, Em_TT, Em_TT]
    exact ZFSet.mem_union.symm
  substitution f d r hf hd hr h := by
    obtain ⟨d, rfl⟩ := isSet_iff.1 h
    have hs : Small.{u} r := by
      have : r ⊆ Set.range (fun a : T d => Classical.epsilon
          (fun b => ZFSet.pair a.1 b ∈ f)) := by
        intro b hb
        obtain ⟨a, ha⟩ := (hr (T b)).1 (Em_T.2 hb)
        have had := (hd a).2 ⟨_, ha⟩
        obtain ⟨a, had, rfl⟩ := had
        refine ⟨⟨a, had⟩, ?_⟩
        have h1 := Classical.epsilon_spec (p := fun b => ZFSet.pair a b ∈ f) ⟨b, mapsT.1 ha⟩
        exact T_inj (hf.2 _ _ _ (mapsT.2 h1) ha)
      have : Small.{u} (T d) := ZFSet.small_coe d
      exact small_subset ‹r ⊆ _›
    refine isSet_iff.2 ⟨ZFSet.range (fun x : r => x.1), Set.ext fun w => ?_⟩
    simp [T]
  amalgamation x z hx h := by
    obtain ⟨x, rfl⟩ := isSet_iff.1 hx
    refine isSet_iff.2 ⟨x.sUnion, Set.ext fun w => ?_⟩
    rw [← Em_T, h]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hw⟩
      exact ZFSet.mem_sUnion.2 ⟨y, hy, Em_TT.1 hw⟩
    · intro hw
      obtain ⟨y, hy, hw⟩ := ZFSet.mem_sUnion.1 hw
      exact ⟨T y, Em_TT.2 hy, Em_TT.2 hw⟩
  regularity x hx := by
    obtain ⟨_, y, hy, rfl⟩ := hx
    refine ⟨T (ZFSet.mem_wf.min x ⟨y, hy⟩), Em_T.2 (ZFSet.mem_wf.min_mem x _), ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, h⟩
    exact ZFSet.mem_wf.not_lt_min x hz (Em_TT.1 h)
  infinity := by
    refine ⟨T ZFSet.omega, isSet_iff.2 ⟨_, rfl⟩, ⟨T ∅, Em_TT.2 ZFSet.omega_zero, ?_⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ZFSet.notMem_empty z hz
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨T (Insert.insert z z), Em_TT.2 (ZFSet.omega_succ hz), fun u => ?_⟩
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (ZFSet.mem_insert_iff.1 hw).symm.imp Em_TT.2 (congrArg T)
      · rintro (⟨w, hw, rfl⟩ | rfl)
        · exact Em_TT.2 (ZFSet.mem_insert_iff.2 (Or.inr hw))
        · exact Em_TT.2 (ZFSet.mem_insert_iff.2 (Or.inl rfl))
  choice := by
    classical
    let c : Set ZFSet.{u} := {p | ∃ x : ZFSet.{u}, ∃ h : ∃ z, z ∈ x, p = ZFSet.pair x h.choose}
    have hc : ∀ x y, ZFSet.pair x y ∈ c ↔ ∃ h : ∃ z, z ∈ x, y = h.choose := by
      intro x y
      constructor
      · rintro ⟨x', h, e⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e
        exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨x, h, rfl⟩
    refine ⟨c, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨p, ⟨x, h, rfl⟩, rfl⟩
      exact ⟨_, _, opT.2 rfl⟩
    · rintro a b b' ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := opSet hp
      obtain ⟨-, b', rfl⟩ := opSet hq
      obtain ⟨h, rfl⟩ := (hc a b).1 (mapsT.1 ⟨p, hp, hp'⟩)
      obtain ⟨h', rfl⟩ := (hc a b').1 (mapsT.1 ⟨q, hq, hq'⟩)
      rfl
    · intro x
      constructor
      · rintro ⟨y, p, hp, hp'⟩
        obtain ⟨⟨a, rfl⟩, b, rfl⟩ := opSet hp
        obtain ⟨⟨z, h⟩, -⟩ := (hc a b).1 (mapsT.1 ⟨p, hp, hp'⟩)
        exact ⟨isSet_iff.2 ⟨a, rfl⟩, T z, Em_TT.2 h⟩
      · rintro ⟨h1, _, z, hz, rfl⟩
        obtain ⟨a, rfl⟩ := isSet_iff.1 h1
        have h : ∃ z, z ∈ a := ⟨z, hz⟩
        exact ⟨T h.choose, mapsT.2 ((hc _ _).2 ⟨h, rfl⟩)⟩
    · rintro x y ⟨p, hp, hp'⟩
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := opSet hp
      obtain ⟨h, rfl⟩ := (hc a b).1 (mapsT.1 ⟨p, hp, hp'⟩)
      exact Em_TT.2 h.choose_spec

end OMA.P_mo_466606_c2

open OMA.P_mo_466606_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_466606_c2.main := by
  intro M E hM
  obtain ⟨F, hF⟩ := exists_hier hM
  obtain ⟨U, hU⟩ := comp hM (fun x => ∃ y, E x y)
  have hU' : ∀ x, E x U ↔ ∃ y, E x y := fun x => ⟨fun h => ⟨U, h⟩, fun h => (hU x).2 ⟨h, h⟩⟩
  refine ⟨⟨F, hF, fun G hG => hier_uniq hM hG hF⟩,
    ⟨U, hU', fun W hW => hM.extent _ _ fun x => by rw [hW x, hU' x]⟩,
    ⟨U, ⟨F, hF, fun x => ⟨fun h => all_ranked hM hF x ((hU' x).1 h),
      fun ⟨_, v, _, h⟩ => (hU' x).2 ⟨v, h⟩⟩⟩,
      fun W hW => hM.extent _ _ fun x => by rw [vn_iff hM hW x, hU' x]⟩,
    fun W V hW hV => hM.extent _ _ fun x => by
      rw [vn_iff hM hV x, hW x]⟩
