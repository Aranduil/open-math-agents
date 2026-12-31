import OMAStatements.S_mo_363473
import Mathlib

-- Credit: @pankajarm

namespace OMA.X363473

open OMA.S_mo_363473

section
variable (S : ProvabilitySystem)

lemma hK {H X : S.Form} (h : S.Prov X) : S.Prov (S.imp H X) := S.mp (S.axK X H) h

lemma hmp {H X Y : S.Form} (h1 : S.Prov (S.imp H (S.imp X Y))) (h2 : S.Prov (S.imp H X)) :
    S.Prov (S.imp H Y) := S.mp (S.mp (S.axS H X Y) h1) h2

lemma iself (A : S.Form) : S.Prov (S.imp A A) :=
  S.mp (S.mp (S.axS A (S.imp A A) A) (S.axK A (S.imp A A))) (S.axK A A)

lemma trans' {A B C : S.Form} (h1 : S.Prov (S.imp A B)) (h2 : S.Prov (S.imp B C)) :
    S.Prov (S.imp A C) := hmp S (hK S h2) h1

lemma flip' {X Y Z : S.Form} (h : S.Prov (S.imp X (S.imp Y Z))) :
    S.Prov (S.imp Y (S.imp X Z)) :=
  hmp S (hmp S (hK S (S.axS X Y Z)) (hK S h)) (S.axK Y X)

lemma contra {A B : S.Form} (h : S.Prov (S.imp A B)) :
    S.Prov (S.imp (fNeg S B) (fNeg S A)) := by
  unfold fNeg
  -- under H = B -> bot, show A -> bot
  have h1 : S.Prov (S.imp (S.imp B S.bot) (S.imp A (S.imp B S.bot))) := S.axK _ _
  have h2 : S.Prov (S.imp (S.imp B S.bot) (S.imp A B)) := hK S h
  have h3 : S.Prov (S.imp (S.imp B S.bot)
      (S.imp (S.imp A (S.imp B S.bot)) (S.imp (S.imp A B) (S.imp A S.bot)))) := hK S (S.axS _ _ _)
  exact hmp S (hmp S h3 h1) h2

lemma boxmono {A B : S.Form} (h : S.Prov (S.imp A B)) : S.Prov (S.imp (S.box A) (S.box B)) :=
  S.mp (S.hbl2 A B) (S.hbl1 h)

lemma boxbot_alldec : S.Prov (S.imp (S.box S.bot) (AllDecidable S)) := by
  unfold AllDecidable
  apply S.forall_intro
  intro φ
  unfold fOr
  have : S.Prov (S.imp (S.box S.bot) (S.box (fNeg S φ))) := boxmono S (S.axK S.bot φ)
  exact trans' S this (S.axK _ _)

lemma godel2 (hc : Consistent S) : ¬ S.Prov (Con S) := by
  intro hC
  obtain ⟨G, f1, f2⟩ := S.godel_fixed
  have a : S.Prov (S.imp (S.box G) (S.box (S.imp (S.box G) S.bot))) := boxmono S f1
  have b : S.Prov (S.imp (S.box G) (S.imp (S.box (S.box G)) (S.box S.bot))) :=
    trans' S a (S.hbl2 _ _)
  have c : S.Prov (S.imp (S.box G) (S.box S.bot)) := hmp S b (S.hbl3 G)
  have d : S.Prov (S.imp (fNeg S G) (S.box G)) := trans' S (contra S f2) (S.axDNE _)
  have e : S.Prov (S.imp (fNeg S G) (S.box S.bot)) := trans' S d c
  have f : S.Prov (S.imp (Con S) G) := trans' S (contra S e) (S.axDNE _)
  have hG : S.Prov G := S.mp f hC
  exact hc (S.mp (S.mp f1 hG) (S.hbl1 hG))

lemma part1 : S.Prov (S.imp (ExistsUndecidable S) (Con S)) := contra S (boxbot_alldec S)

lemma part2 : S.Prov (S.imp (fNeg S (Con S)) (AllDecidable S)) :=
  trans' S (S.axDNE _) (boxbot_alldec S)

lemma part3 (hc : Consistent S) : ¬ S.Prov (ExistsUndecidable S) :=
  fun h => godel2 S hc (S.mp (part1 S) h)

lemma part4 (hc : Consistent S) : ¬ addAxiom S (fNeg S (Con S)) S.bot :=
  fun h => godel2 S hc (S.mp (S.axDNE _) h)

end

def R (w v : Fin 3) : Prop := w = 2 ∧ v ≠ 2

def M : ProvabilitySystem where
  Form := Fin 3 → Prop
  bot := fun _ => False
  imp := fun A B w => A w → B w
  box := fun A w => ∀ v, R w v → A v
  forallForm := fun P w => ∀ φ, P φ w
  Prov := fun A => ∀ w, A w
  mp := fun h1 h2 w => h1 w (h2 w)
  axK := fun _ _ _ a _ => a
  axS := fun _ _ _ _ f g a => f a (g a)
  axDNE := fun _ _ h => Classical.byContradiction h
  forall_intro := fun _ _ h w a φ => h φ w a
  forall_elim := fun _ φ _ h => h φ
  hbl1 := fun h _ v _ => h v
  hbl2 := fun _ _ _ h1 h2 v hv => h1 v hv (h2 v hv)
  hbl3 := fun _ w _ v hv u hu => absurd hu.1 hv.2
  godel_fixed := by
    refine ⟨fun w => w = 2, fun w hw hb => ?_, fun w h => ?_⟩
    · exact absurd (hb 0 ⟨hw, by decide⟩) (by decide)
    · by_contra hne
      exact h (fun v hv => absurd hv.1 hne)

lemma M_cons : Consistent M := fun h => h 0

lemma M_notall : ¬ M.Prov (AllDecidable M) := by
  intro h
  have := h 2 (fun w => w = 0)
  simp only [fOr, fNeg, M] at this
  have h1 := this (fun hb => absurd (hb 1 ⟨rfl, by decide⟩) (by decide))
  exact h1 0 ⟨rfl, by decide⟩ rfl

theorem sol : type_of% @OMA.S_mo_363473.main :=
  ⟨fun S => ⟨part1 S, part2 S, godel2 S, part3 S, fun hc => ⟨part4 S hc, part2 S⟩⟩,
   M, M_cons, part3 M M_cons, M_notall, part4 M M_cons, part2 M⟩

end OMA.X363473

theorem OMA.solution : type_of% @OMA.S_mo_363473.main := OMA.X363473.sol
