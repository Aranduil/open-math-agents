import OMAStatements.S_mo_301412
import Mathlib.Tactic

open OMA.S_mo_301412

namespace OMA.P_mo_301412
universe u
variable {C : SiteCat.{u}} {J : GrothendieckTopology C}
variable {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
variable (P : TorsorOver G (terminalSheaf J))

theorem sieve_eq {U : C.Obj} {S T : Sieve C U}
    (h : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f ↔ T.mem f) : S = T := by
  cases S
  cases T
  congr
  funext V f
  exact propext (h f)

theorem sep (X : Sheaf J) {U : C.Obj} {S : Sieve C U} (cov : J.cov U S)
    {x y : X.sec U} (h : ∀ {V} (f : C.Hom V U), S.mem f → X.res f x = X.res f y) : x = y := by
  obtain ⟨z, hz, uniq⟩ := X.glue S cov (fun f _ => X.res f y) (fun f _ g => (X.res_comp g f y).symm)
  exact (uniq x (fun f hf => h f hf)).trans (uniq y (fun _ _ => rfl)).symm

theorem lcan (K : GroupSheaf J) {U : C.Obj} (a : K.toSheaf.sec U) {b c}
    (h : K.mul a b = K.mul a c) : b = c := by
  simpa only [← K.mul_assoc, K.inv_mul, K.one_mul] using congrArg (K.mul (K.inv a)) h

theorem rcan (K : GroupSheaf J) {U : C.Obj} (a : K.toSheaf.sec U) {b c}
    (h : K.mul b a = K.mul c a) : b = c := by
  simpa only [K.mul_assoc, K.mul_inv, K.mul_one] using congrArg (fun v => K.mul v (K.inv a)) h

def qs (U : C.Obj) :=
  {q : ∀ {V : C.Obj}, C.Hom V U → P.total.sec V → H.toSheaf.sec V //
    (∀ {V W : C.Obj} (f : C.Hom V U) (g : C.Hom W V) (x : P.total.sec V),
      H.toSheaf.res g (q f x) = q (C.comp f g) (P.total.res g x)) ∧
    (∀ {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) (g : G.toSheaf.sec V),
      H.mul (E.π.map g) (q f (P.act x g)) = q f x)}

def qr {U V : C.Obj} (f : C.Hom V U) (q : qs E P U) : qs E P V :=
  ⟨fun g x => q.val (C.comp f g) x,
    fun g k x => by rw [q.property.1, C.comp_assoc],
    fun g x k => q.property.2 (C.comp f g) x k⟩

theorem qglue {U : C.Obj} (S : Sieve C U) (cov : J.cov U S)
    (s : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → qs E P V)
    (hs : ∀ {V W : C.Obj} (f : C.Hom V U) (hf : S.mem f) (g : C.Hom W V),
      qr E P g (s f hf) = s (C.comp f g) (S.down g hf)) :
    ∃ q : qs E P U, (∀ {V} (f : C.Hom V U) (hf : S.mem f), qr E P f q = s f hf) ∧
      (∀ q' : qs E P U, (∀ {V} (f : C.Hom V U) (hf : S.mem f), qr E P f q' = s f hf) → q' = q) := by
  classical
  let v {V W : C.Obj} (f : C.Hom V U) (x : P.total.sec V) (g : C.Hom W V)
      (hg : S.mem (C.comp f g)) := (s (C.comp f g) hg).val (C.id W) (P.total.res g x)
  have same {Z : C.Obj} {a b : C.Hom Z U} (hab : a = b) (ha : S.mem a) (hb : S.mem b)
      (x : P.total.sec Z) : (s a ha).val (C.id Z) x = (s b hb).val (C.id Z) x := by
    subst b
    rfl
  have hv {V W Z : C.Obj} (f : C.Hom V U) (x : P.total.sec V) (g : C.Hom W V)
      (hg : S.mem (C.comp f g)) (k : C.Hom Z W) :
      H.toSheaf.res k (v f x g hg) = v f x (C.comp g k) ((pullbackSieve C S f).down k hg) := by
    have hn := (s (C.comp f g) hg).property.1 (C.id W) k (P.total.res g x)
    rw [C.id_comp, ← P.total.res_comp] at hn
    change _ = _
    unfold v
    rw [hn]
    have h := congrArg (fun q : qs E P Z => q.val (C.id Z) (P.total.res (C.comp g k) x))
      (hs (C.comp f g) hg k)
    change (s (C.comp f g) hg).val (C.comp k (C.id Z)) _ = _ at h
    rw [C.comp_id] at h
    rw [h]
    exact same (C.comp_assoc f g k) _ _ _
  let gl {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) :=
    H.toSheaf.glue (pullbackSieve C S f) (J.cov_pullback f cov) (v f x) (hv f x)
  let val {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) := Classical.choose (gl f x)
  have hv' {V W : C.Obj} (f : C.Hom V U) (x : P.total.sec V) (g : C.Hom W V)
      (hg : S.mem (C.comp f g)) : H.toSheaf.res g (val f x) = v f x g hg :=
    (Classical.choose_spec (gl f x)).1 g hg
  have hv'' {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) (hf : S.mem f) :
      val f x = (s f hf).val (C.id V) x := by
    have h := hv' f x (C.id V) (by rwa [C.comp_id])
    rw [H.toSheaf.res_id] at h
    unfold v at h
    simpa only [C.comp_id, P.total.res_id] using h
  let q : qs E P U := ⟨val, ?_, ?_⟩
  · refine ⟨q, ?_, ?_⟩
    · intro V f hf
      apply Subtype.ext
      funext W g x
      change val (C.comp f g) x = (s f hf).val g x
      rw [hv'' _ _ (S.down g hf), ← hs f hf g]
      change (s f hf).val (C.comp g (C.id W)) x = _
      rw [C.comp_id]
    · intro q' h
      apply Subtype.ext
      funext V f x
      apply (Classical.choose_spec (gl f x)).2
      intro W g hg
      rw [q'.property.1]
      have he := congrArg (fun t : qs E P W => t.val (C.id W) (P.total.res g x)) (h (C.comp f g) hg)
      change q'.val (C.comp (C.comp f g) (C.id W)) _ = _ at he
      rwa [C.comp_id] at he
  · intro V W f g x
    apply sep H.toSheaf (J.cov_pullback (C.comp f g) cov)
    intro Z k hk
    rw [← H.toSheaf.res_comp, hv' _ _ _ (by rwa [← C.comp_assoc]), hv' _ _ _ hk]
    unfold v
    rw [← P.total.res_comp]
    exact same (C.comp_assoc f g k).symm _ _ _
  · intro V f x g
    apply sep H.toSheaf (J.cov_pullback f cov)
    intro W k hk
    rw [H.res_mul, ← E.π.nat, hv' _ _ _ hk, hv' _ _ _ hk]
    unfold v
    rw [P.act_res]
    exact (s (C.comp f k) hk).property.2 (C.id W) (P.total.res k x) (G.toSheaf.res k g)

def quotientSheaf : Sheaf J where
  sec := qs E P
  res := qr E P
  res_id q := Subtype.ext (by funext V f x; exact congrArg (fun k => q.val k x) (C.id_comp f))
  res_comp g f q := Subtype.ext (by funext V k x; exact congrArg (fun l => q.val l x) (C.comp_assoc f g k))
  glue := qglue E P

def avail (U : C.Obj) : Sieve C U where
  mem {V} _ := Nonempty (P.total.sec V)
  down f h := ⟨P.total.res f h.some⟩

theorem avail_cov (U : C.Obj) : J.cov U (avail P U) := by
  convert P.locally_split (U := U) PUnit.unit using 2
  congr
  funext V f
  exact propext ⟨fun h => ⟨h.some, rfl⟩, fun ⟨x, _⟩ => ⟨x⟩⟩

def shift {U : C.Obj} (q : qs E P U) (h : H.toSheaf.sec U) : qs E P U :=
  ⟨fun f x => H.mul (q.val f x) (H.toSheaf.res f h),
    fun f g x => by rw [H.res_mul, q.property.1, ← H.toSheaf.res_comp],
    fun f x g => by rw [← H.mul_assoc, q.property.2]⟩

theorem diff_ind {U V : C.Obj} (q r : qs E P U) (f : C.Hom V U) (x y : P.total.sec V) :
    H.mul (H.inv (q.val f x)) (r.val f x) = H.mul (H.inv (q.val f y)) (r.val f y) := by
  obtain ⟨g, hg, _⟩ := P.simply_trans x y rfl
  apply lcan H (q.val f x)
  rw [← H.mul_assoc, H.mul_inv, H.one_mul, ← q.property.2 f x g, ← r.property.2 f x g, hg]
  rw [H.mul_assoc, ← H.mul_assoc (q.val f y), H.mul_inv, H.one_mul]

theorem delta_ex {U : C.Obj} (x y : P.total.sec U) :
    ∃ g : G.toSheaf.sec U, P.act x g = y ∧
      ∀ g' : G.toSheaf.sec U, P.act x g' = y → g' = g :=
  P.simply_trans x y rfl

noncomputable def delta {U : C.Obj} (x y : P.total.sec U) := Classical.choose (delta_ex P x y)

theorem delta_spec {U : C.Obj} (x y : P.total.sec U) : P.act x (delta P x y) = y :=
  (Classical.choose_spec (delta_ex P x y)).1

theorem delta_eq {U : C.Obj} {x y : P.total.sec U} {g : G.toSheaf.sec U}
    (h : P.act x g = y) : g = delta P x y :=
  (Classical.choose_spec (delta_ex P x y)).2 g h

noncomputable def pmap {U : C.Obj} (p : P.total.sec U) : qs E P U :=
  ⟨fun f x => E.π.map (delta P x (P.total.res f p)),
    fun f g x => by
      rw [← E.π.nat]
      congr 1
      apply delta_eq
      rw [← P.act_res, delta_spec, P.total.res_comp],
    fun f x g => by
      rw [← E.π.map_mul]
      congr 1
      apply delta_eq
      rw [← P.act_mul, delta_spec]⟩

theorem pmap_act {U : C.Obj} (p : P.total.sec U) (g : G.toSheaf.sec U) :
    pmap E P (P.act p g) = shift E P (pmap E P p) (E.π.map g) := by
  apply Subtype.ext
  funext V f x
  change E.π.map (delta P x (P.total.res f (P.act p g))) =
    H.mul (E.π.map (delta P x (P.total.res f p))) (H.toSheaf.res f (E.π.map g))
  rw [← E.π.nat, ← E.π.map_mul]
  exact congrArg E.π.map (delta_eq P (by rw [← P.act_mul, delta_spec, P.act_res])).symm

def hTorsor : TorsorOver H (terminalSheaf J) where
  total := quotientSheaf E P
  proj := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  act := shift E P
  act_one q := Subtype.ext (by funext V f x; exact (congrArg (H.mul (q.val f x)) (H.res_one f)).trans (H.mul_one _))
  act_mul q a b := Subtype.ext (by funext V f x; change H.mul (H.mul _ _) _ = H.mul _ (H.toSheaf.res f _); rw [H.res_mul, H.mul_assoc])
  act_res f q a := Subtype.ext (by funext V g x; exact congrArg (H.mul (q.val (C.comp f g) x)) (H.toSheaf.res_comp g f a))
  proj_act _ _ := rfl
  simply_trans := by
    classical
    intro U q r _
    let d {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) :=
      H.mul (H.inv (q.val f x)) (r.val f x)
    have dn {V W : C.Obj} (f : C.Hom V U) (g : C.Hom W V) (x : P.total.sec V) :
        H.toSheaf.res g (d f x) = d (C.comp f g) (P.total.res g x) := by
      unfold d
      rw [H.res_mul, H.res_inv, q.property.1, r.property.1]
    obtain ⟨h, hh, hu⟩ := H.toSheaf.glue (avail P U) (avail_cov P U)
      (fun f hf => d f hf.some) (fun f hf g => (dn f g hf.some).trans (diff_ind E P q r _ _ _))
    have he {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) :
        H.toSheaf.res f h = d f x := (hh f ⟨x⟩).trans (diff_ind E P q r f _ x)
    refine ⟨h, Subtype.ext ?_, ?_⟩
    · funext V f x
      change H.mul (q.val f x) (H.toSheaf.res f h) = r.val f x
      rw [he]
      unfold d
      rw [← H.mul_assoc, H.mul_inv, H.one_mul]
    · intro h' hh'
      apply hu h'
      intro V f hf
      apply lcan H (q.val f hf.some)
      have e := congrArg (fun t : qs E P U => t.val f hf.some) hh'
      change H.mul (q.val f hf.some) (H.toSheaf.res f h') = r.val f hf.some at e
      rw [e]
      unfold d
      rw [← H.mul_assoc, H.mul_inv, H.one_mul]
  locally_split := by
    intro U z
    apply J.cov_trans (avail_cov P U)
    intro V f hf
    convert J.cov_top V using 2
    apply sieve_eq
    intro W g
    exact ⟨fun _ => trivial, fun _ => ⟨pmap E P (P.total.res g hf.some), rfl⟩⟩

theorem determine {U : C.Obj} {q r : qs E P U} (x : P.total.sec U)
    (h : q.val (C.id U) x = r.val (C.id U) x) : q = r := by
  apply Subtype.ext
  funext V f y
  obtain ⟨g, hg, _⟩ := P.simply_trans (P.total.res f x) y rfl
  apply lcan H (E.π.map g)
  rw [← hg, q.property.2, r.property.2]
  simpa only [q.property.1, r.property.1, C.id_comp] using congrArg (H.toSheaf.res f) h

noncomputable def fTorsor : TorsorOver F (quotientSheaf E P) where
  total := P.total
  proj := ⟨pmap E P, fun f p => Subtype.ext (by
    funext V g x
    exact congrArg (fun t => E.π.map (delta P x t)) (P.total.res_comp g f p).symm)⟩
  act p a := P.act p (E.ι.map a)
  act_one p := by rw [E.ι.map_one, P.act_one]
  act_mul p a b := by rw [E.ι.map_mul, P.act_mul]
  act_res f p a := by rw [P.act_res, E.ι.nat]
  proj_act p a := by
    have h := (E.exact (E.ι.map a)).2 ⟨a, rfl⟩
    apply Subtype.ext
    funext V f x
    change (pmap E P (P.act p (E.ι.map a))).val f x = _
    rw [pmap_act, h]
    change H.mul ((pmap E P p).val f x) (H.toSheaf.res f _) = _
    rw [H.res_one, H.mul_one]
  simply_trans := by
    intro U x y h
    let g := delta P x y
    have hg : P.act x g = y := delta_spec P x y
    have he := congrArg (fun q : qs E P U => q.val (C.id U) x) h
    change (pmap E P x).val (C.id U) x = (pmap E P y).val (C.id U) x at he
    rw [← hg, pmap_act] at he
    change (pmap E P x).val (C.id U) x =
      H.mul ((pmap E P x).val (C.id U) x) (H.toSheaf.res (C.id U) (E.π.map g)) at he
    rw [H.toSheaf.res_id] at he
    have hk := lcan H _ (he.symm.trans (H.mul_one _).symm)
    obtain ⟨a, ha⟩ := (E.exact g).1 hk
    refine ⟨a, ?_, ?_⟩
    · change P.act x (E.ι.map a) = y
      rwa [ha]
    · intro a' ha'
      exact E.ι_inj a' a ((delta_eq P ha').trans ha.symm)
  locally_split := by
    intro U q
    apply J.cov_trans (avail_cov P U)
    intro V f hf
    let x := hf.some
    apply J.cov_trans (E.π_epi (q.val f x))
    intro W g hg
    obtain ⟨a, ha⟩ := hg
    convert J.cov_top W using 2
    apply sieve_eq
    intro Z k
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    let l := C.comp g k
    let y := P.total.res l x
    let b := G.toSheaf.res k a
    refine ⟨P.act y b, ?_⟩
    change pmap E P (P.act y b) = qr E P (C.comp f l) q
    apply determine E P y
    change E.π.map (delta P y (P.total.res (C.id Z) (P.act y b))) = q.val (C.comp (C.comp f l) (C.id Z)) y
    rw [P.total.res_id, ← delta_eq P (rfl : P.act y b = P.act y b), C.comp_id]
    change E.π.map (G.toSheaf.res k a) = q.val (C.comp f (C.comp g k)) (P.total.res (C.comp g k) x)
    rw [E.π.nat, ha, ← H.toSheaf.res_comp, q.property.1]

end OMA.P_mo_301412

open OMA.P_mo_301412

theorem OMA.solution : type_of% @OMA.S_mo_301412.main := by
  intro C J F G H E hH hF P
  obtain ⟨T, ⟨rep⟩⟩ := hH (hTorsor E P)
  exact hF (hTorsor E P) T rep (fTorsor E P)
