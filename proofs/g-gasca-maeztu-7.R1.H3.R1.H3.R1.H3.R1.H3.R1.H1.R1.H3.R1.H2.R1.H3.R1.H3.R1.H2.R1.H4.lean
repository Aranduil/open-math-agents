import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Five signed tables

The matching scan, fibres and lists below are adapted from @drdedge's
Gasca–Maeztu reduction in lefttosolve2/open-math-agents, PR #417091, step
g-gasca-maeztu-7.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1
(Apache-2.0, adapting PR #396481). These five matching lists certify two
incidence bounds and, on the tilted table, a bound on the number of
matchings containing any given pair of distinct cells.
-/

namespace FiveSigned
open Finset
private abbrev Cell:= Fin 7 × Fin 7 × Fin 7
private abbrev Match:= Finset Cell
private abbrev Group:= Finset Match
private structure Fits (table l: Match): Prop where
  sub: l⊆ table
  seven: l.card=7
  first: l.image Prod.fst= univ
  second: l.image (fun z => z.2.1)= univ
  third: l.image (fun z => z.2.2)= univ
private def signedTable (h j k: Fin 7→ ℤ) (b c d: Fin 7→ ZMod 2) (C: ℤ): Match :=
  univ.filter fun z => h z.1 + j z.2.1 + k z.2.2= C∧ b z.1 + c z.2.1 + d z.2.2=0
private def fiveH: Fin 7→ ℤ:= ![-2,-1,-1,0,1,1,2]
private def fiveB (i j: ZMod 2): Fin 7→ ZMod 2:= ![i,0,1,j,0,1,i+j]
private def fiveTable (i j: ZMod 2): Match :=
  signedTable fiveH fiveH fiveH (fiveB i j) (fiveB i j) (fiveB i j) 0
private def tiltH (k: ℕ): Fin 7→ ℤ :=
  if k=1 then ![-2,-1,-1,0,0,1,1] else ![-2,-2,-1,0,0,1,1]
private def tiltB (k: ℕ): Fin 7→ ZMod 2 :=
  if k=1 then ![1,0,1,0,1,0,1] else ![0,1,1,0,1,0,1]
private def tiltTable (l m n: ℕ): Match :=
  signedTable (tiltH l) (tiltH m) (tiltH n) (tiltB l) (tiltB m) (tiltB n) (-1)
private def ms2: List (List Cell):= [
  [(0,5,5),(1,6,1),(2,2,6),(3,1,4),(4,4,0),(5,3,2),(6,0,3)],
  [(0,4,4),(1,1,6),(2,6,2),(3,2,5),(4,3,1),(5,5,0),(6,0,3)],
  [(0,6,3),(1,3,4),(2,2,6),(3,5,2),(4,4,0),(5,0,5),(6,1,1)],
  [(0,5,5),(1,3,4),(2,6,2),(3,0,6),(4,4,0),(5,2,3),(6,1,1)],
  [(0,5,5),(1,4,3),(2,2,6),(3,6,0),(4,0,4),(5,3,2),(6,1,1)],
  [(0,3,6),(1,4,3),(2,6,2),(3,2,5),(4,0,4),(5,5,0),(6,1,1)],
  [(0,4,4),(1,1,6),(2,5,3),(3,6,0),(4,3,1),(5,0,5),(6,2,2)],
  [(0,3,6),(1,6,1),(2,5,3),(3,1,4),(4,4,0),(5,0,5),(6,2,2)],
  [(0,6,3),(1,1,6),(2,3,5),(3,4,1),(4,0,4),(5,5,0),(6,2,2)],
  [(0,4,4),(1,6,1),(2,3,5),(3,0,6),(4,1,3),(5,5,0),(6,2,2)],
  [(0,4,4),(1,6,1),(2,2,6),(3,5,2),(4,1,3),(5,0,5),(6,3,0)],
  [(0,5,5),(1,1,6),(2,6,2),(3,4,1),(4,0,4),(5,2,3),(6,3,0)]]
private def ms3: List (List Cell):= [
  [(0,5,5),(1,6,2),(2,1,6),(3,2,4),(4,4,0),(5,3,1),(6,0,3)],
  [(0,4,4),(1,2,6),(2,6,1),(3,1,5),(4,3,2),(5,5,0),(6,0,3)],
  [(0,3,6),(1,5,3),(2,6,1),(3,2,4),(4,4,0),(5,0,5),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,4),(3,5,1),(4,4,0),(5,0,5),(6,1,2)],
  [(0,5,5),(1,2,6),(2,4,3),(3,6,0),(4,0,4),(5,3,1),(6,1,2)],
  [(0,4,4),(1,3,5),(2,6,1),(3,0,6),(4,2,3),(5,5,0),(6,1,2)],
  [(0,4,4),(1,5,3),(2,1,6),(3,6,0),(4,3,2),(5,0,5),(6,2,1)],
  [(0,5,5),(1,6,2),(2,3,4),(3,0,6),(4,4,0),(5,1,3),(6,2,1)],
  [(0,3,6),(1,6,2),(2,4,3),(3,1,5),(4,0,4),(5,5,0),(6,2,1)],
  [(0,6,3),(1,3,5),(2,1,6),(3,4,2),(4,0,4),(5,5,0),(6,2,1)],
  [(0,4,4),(1,6,2),(2,1,6),(3,5,1),(4,2,3),(5,0,5),(6,3,0)],
  [(0,5,5),(1,2,6),(2,6,1),(3,4,2),(4,0,4),(5,1,3),(6,3,0)]]
private def ms4: List (List Cell):= [
  [(0,4,5),(1,2,6),(2,6,1),(3,1,4),(4,5,0),(5,3,2),(6,0,3)],
  [(0,5,4),(1,6,2),(2,1,6),(3,2,5),(4,3,1),(5,4,0),(6,0,3)],
  [(0,4,5),(1,2,6),(2,5,3),(3,6,0),(4,3,1),(5,0,4),(6,1,2)],
  [(0,3,6),(1,4,3),(2,6,1),(3,2,5),(4,5,0),(5,0,4),(6,1,2)],
  [(0,4,5),(1,2,6),(2,6,1),(3,3,3),(4,5,0),(5,0,4),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,5),(3,4,1),(4,5,0),(5,0,4),(6,1,2)],
  [(0,4,5),(1,3,4),(2,6,1),(3,0,6),(4,5,0),(5,2,3),(6,1,2)],
  [(0,5,4),(1,2,6),(2,6,1),(3,3,3),(4,0,5),(5,4,0),(6,1,2)],
  [(0,4,5),(1,6,2),(2,1,6),(3,3,3),(4,5,0),(5,0,4),(6,2,1)],
  [(0,5,4),(1,4,3),(2,1,6),(3,6,0),(4,0,5),(5,3,2),(6,2,1)],
  [(0,3,6),(1,6,2),(2,5,3),(3,1,4),(4,0,5),(5,4,0),(6,2,1)],
  [(0,5,4),(1,6,2),(2,1,6),(3,3,3),(4,0,5),(5,4,0),(6,2,1)],
  [(0,6,3),(1,3,4),(2,1,6),(3,5,2),(4,0,5),(5,4,0),(6,2,1)],
  [(0,5,4),(1,6,2),(2,3,5),(3,0,6),(4,1,3),(5,4,0),(6,2,1)],
  [(0,4,5),(1,2,6),(2,6,1),(3,5,2),(4,1,3),(5,0,4),(6,3,0)],
  [(0,5,4),(1,6,2),(2,1,6),(3,4,1),(4,0,5),(5,2,3),(6,3,0)]]
private def ms5: List (List Cell):= [
  [(0,4,5),(1,1,6),(2,6,2),(3,2,4),(4,5,0),(5,3,1),(6,0,3)],
  [(0,5,4),(1,6,1),(2,2,6),(3,1,5),(4,3,2),(5,4,0),(6,0,3)],
  [(0,4,5),(1,5,3),(2,2,6),(3,6,0),(4,3,2),(5,0,4),(6,1,1)],
  [(0,6,3),(1,3,5),(2,2,6),(3,4,2),(4,5,0),(5,0,4),(6,1,1)],
  [(0,3,6),(1,5,3),(2,6,2),(3,2,4),(4,0,5),(5,4,0),(6,1,1)],
  [(0,5,4),(1,3,5),(2,6,2),(3,0,6),(4,2,3),(5,4,0),(6,1,1)],
  [(0,3,6),(1,6,1),(2,4,3),(3,1,5),(4,5,0),(5,0,4),(6,2,2)],
  [(0,4,5),(1,6,1),(2,3,4),(3,0,6),(4,5,0),(5,1,3),(6,2,2)],
  [(0,5,4),(1,1,6),(2,4,3),(3,6,0),(4,0,5),(5,3,1),(6,2,2)],
  [(0,6,3),(1,1,6),(2,3,4),(3,5,1),(4,0,5),(5,4,0),(6,2,2)],
  [(0,4,5),(1,1,6),(2,6,2),(3,5,1),(4,2,3),(5,0,4),(6,3,0)],
  [(0,5,4),(1,6,1),(2,2,6),(3,4,2),(4,0,5),(5,1,3),(6,3,0)]]
private def ms6: List (List Cell):= [
  [(0,4,5),(1,2,6),(2,5,2),(3,6,1),(4,1,4),(5,3,0),(6,0,3)],
  [(0,4,5),(1,6,2),(2,1,6),(3,2,4),(4,5,1),(5,3,0),(6,0,3)],
  [(0,3,6),(1,6,2),(2,2,5),(3,5,0),(4,1,4),(5,4,1),(6,0,3)],
  [(0,3,6),(1,1,5),(2,5,2),(3,2,4),(4,6,0),(5,4,1),(6,0,3)],
  [(0,5,4),(1,2,6),(2,4,3),(3,6,1),(4,0,5),(5,3,0),(6,1,2)],
  [(0,6,3),(1,4,4),(2,2,5),(3,0,6),(4,5,1),(5,3,0),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,4),(3,5,0),(4,0,5),(5,4,1),(6,1,2)],
  [(0,5,4),(1,3,3),(2,2,5),(3,0,6),(4,6,0),(5,4,1),(6,1,2)],
  [(0,4,5),(1,6,2),(2,1,6),(3,5,0),(4,2,3),(5,0,4),(6,3,1)],
  [(0,4,5),(1,2,6),(2,5,2),(3,1,3),(4,6,0),(5,0,4),(6,3,1)],
  [(0,6,3),(1,4,4),(2,1,6),(3,5,0),(4,0,5),(5,2,2),(6,3,1)],
  [(0,5,4),(1,1,5),(2,4,3),(3,0,6),(4,6,0),(5,2,2),(6,3,1)],
  [(0,3,6),(1,1,5),(2,5,2),(3,6,1),(4,2,3),(5,0,4),(6,4,0)],
  [(0,3,6),(1,6,2),(2,2,5),(3,1,3),(4,5,1),(5,0,4),(6,4,0)],
  [(0,5,4),(1,3,3),(2,1,6),(3,6,1),(4,0,5),(5,2,2),(6,4,0)],
  [(0,6,3),(1,1,5),(2,3,4),(3,0,6),(4,5,1),(5,2,2),(6,4,0)]]
private abbrev Fibres:= Fin 7→ List Cell
private def scan (rows: Fibres) (ms: List (List Cell)): List (Fin 7)→ List Cell→ Bool
  | [],a => ms.any (fun m => m == a)
  | i::todoRows,a => (rows i).all fun z =>
    if a.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2)
    then scan rows ms todoRows (z::a)
    else true
variable {table l : Match} {rows : Fibres} {ms : List (List Cell)}
private theorem Fits.unique_coord (h: Fits table l) {p: Cell→ Fin 7}
    (hp: l.image p= univ): Set.InjOn p ↑l:= by
  apply card_image_iff.mp
  rw [hp,card_univ,Fintype.card_fin,h.seven]
private theorem scan_sound (h: Fits table l)
    (cover: ∀ z∈ table,z∈ rows z.1) (todoRows: List (Fin 7)) (a: List Cell)
    (nd: todoRows.Nodup)
    (keep: ∀ z∈ a,z∈ l∧ z.1∉ todoRows)
    (missing: ∀ z∈ l,z∈ a∨ z.1∈ todoRows)
    (ok: scan rows ms todoRows a= true): l∈ ms.map List.toFinset:= by
  induction todoRows generalizing a with
  | nil =>
    rw [scan,List.any_eq_true] at ok
    obtain ⟨m,mm,eq⟩:= ok
    have ma: m= a:= eq_of_beq eq
    subst m
    apply List.mem_map.mpr
    refine ⟨a,mm,?_⟩
    ext z
    rw [List.mem_toFinset]
    exact ⟨fun hz => (keep _ hz).1,fun hz => (missing _ hz).resolve_right (by simp)⟩
  | cons i todoRows ih =>
    have hi: i∈ l.image Prod.fst:= by rw [h.first];exact mem_univ _
    obtain ⟨z,hz,zi⟩:= mem_image.mp hi
    have adm: a.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2)= true:= by
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨wl,out⟩:= keep w hw
      have ne: z≠ w:= fun e => out (List.mem_cons.mpr (.inl (e ▸ zi)))
      have second: z.2.1≠ w.2.1:= fun e => ne (h.unique_coord h.second hz wl e)
      have third: z.2.2≠ w.2.2:= fun e => ne (h.unique_coord h.third hz wl e)
      simp [second,third]
    rw [scan,List.all_eq_true] at ok
    have goNext:= ok z (by rw [← zi]; exact cover _ (h.sub hz))
    rw [if_pos adm] at goNext
    obtain ⟨hd,nd'⟩:= List.nodup_cons.mp nd
    refine ih (z::a) nd' ?_ ?_ goNext
    · intro w hw
      rcases List.mem_cons.mp hw with heq|wa
      · subst w; exact ⟨hz,by rw [zi];exact hd⟩
      exact ⟨(keep _ wa).1,fun h' => (keep _ wa).2 (List.mem_cons.mpr (.inr h'))⟩
    intro w wl
    rcases missing _ wl with wa|wi
    · exact .inl (List.mem_cons.mpr (.inr wa))
    rcases List.mem_cons.mp wi with eq|wi
    · exact .inl (List.mem_cons.mpr (.inl (h.unique_coord h.first wl hz (eq.trans zi.symm))))
    exact .inr wi
private def order7: List (Fin 7):= [6,5,4,3,2,1,0]
private theorem complete (h: Fits table l)
    (cover: ∀ z∈ table,z∈ rows z.1) (ok: scan rows ms order7 []= true) :
    l∈ ms.map List.toFinset:= by
  refine scan_sound h cover order7 [] (by decide +kernel) ?_ ?_ ok
  · simp
  exact fun z _ => .inr ((by decide +kernel: ∀ i: Fin 7,i∈ order7) _)
private theorem signed_cover {rows: Fibres} {a b c: Fin 7→ ℤ}
    {d e f: Fin 7→ ZMod 2} {K: ℤ}
    (cover: ∀ i j k: Fin 7,a i + b j + c k= K∧ d i + e j + f k=0 →
      (i,j,k)∈ rows i): ∀ z∈ signedTable a b c d e f K,z∈ rows z.1:= by
  rintro ⟨i,j,k⟩ hz
  exact cover i j k (mem_filter.mp hz).2
private def rows2: Fibres:= ![
  [(0,3,6),(0,4,4),(0,5,5),(0,6,3)],
  [(1,1,6),(1,3,4),(1,4,3),(1,6,1)],
  [(2,2,6),(2,3,5),(2,5,3),(2,6,2)],
  [(3,0,6),(3,1,4),(3,2,5),(3,3,3),(3,4,1),(3,5,2),(3,6,0)],
  [(4,0,4),(4,1,3),(4,3,1),(4,4,0)],
  [(5,0,5),(5,2,3),(5,3,2),(5,5,0)],
  [(6,0,3),(6,1,1),(6,2,2),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem cover2: ∀ z∈(fiveTable 0 0),z∈ rows2 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem scan2: scan rows2 ms2 order7 []= true:= by decide +kernel
private theorem listed2 {l: Match} (h: Fits (fiveTable 0 0) l) :
    l∈ ms2.map List.toFinset :=
  complete h cover2 scan2
private def rows3: Fibres:= ![
  [(0,3,6),(0,4,4),(0,5,5),(0,6,3)],
  [(1,2,6),(1,3,5),(1,5,3),(1,6,2)],
  [(2,1,6),(2,3,4),(2,4,3),(2,6,1)],
  [(3,0,6),(3,1,5),(3,2,4),(3,4,2),(3,5,1),(3,6,0)],
  [(4,0,4),(4,2,3),(4,3,2),(4,4,0)],
  [(5,0,5),(5,1,3),(5,3,1),(5,5,0)],
  [(6,0,3),(6,1,2),(6,2,1),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem cover3: ∀ z∈(fiveTable 0 1),z∈ rows3 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem scan3: scan rows3 ms3 order7 []= true:= by decide +kernel
private theorem listed3 {l: Match} (h: Fits (fiveTable 0 1) l) :
    l∈ ms3.map List.toFinset :=
  complete h cover3 scan3
private def rows4: Fibres:= ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,2,6),(1,3,4),(1,4,3),(1,6,2)],
  [(2,1,6),(2,3,5),(2,5,3),(2,6,1)],
  [(3,0,6),(3,1,4),(3,2,5),(3,3,3),(3,4,1),(3,5,2),(3,6,0)],
  [(4,0,5),(4,1,3),(4,3,1),(4,5,0)],
  [(5,0,4),(5,2,3),(5,3,2),(5,4,0)],
  [(6,0,3),(6,1,2),(6,2,1),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem cover4: ∀ z∈(fiveTable 1 0),z∈ rows4 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem scan4: scan rows4 ms4 order7 []= true:= by decide +kernel
private theorem listed4 {l: Match} (h: Fits (fiveTable 1 0) l) :
    l∈ ms4.map List.toFinset :=
  complete h cover4 scan4
private def rows5: Fibres:= ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,1,6),(1,3,5),(1,5,3),(1,6,1)],
  [(2,2,6),(2,3,4),(2,4,3),(2,6,2)],
  [(3,0,6),(3,1,5),(3,2,4),(3,4,2),(3,5,1),(3,6,0)],
  [(4,0,5),(4,2,3),(4,3,2),(4,5,0)],
  [(5,0,4),(5,1,3),(5,3,1),(5,4,0)],
  [(6,0,3),(6,1,1),(6,2,2),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem cover5: ∀ z∈(fiveTable 1 1),z∈ rows5 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem scan5: scan rows5 ms5 order7 []= true:= by decide +kernel
private theorem listed5 {l: Match} (h: Fits (fiveTable 1 1) l) :
    l∈ ms5.map List.toFinset :=
  complete h cover5 scan5
private def rows6: Fibres:= ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,1,5),(1,2,6),(1,3,3),(1,4,4),(1,6,2)],
  [(2,1,6),(2,2,5),(2,3,4),(2,4,3),(2,5,2)],
  [(3,0,6),(3,1,3),(3,2,4),(3,4,2),(3,5,0),(3,6,1)],
  [(4,0,5),(4,1,4),(4,2,3),(4,3,2),(4,5,1),(4,6,0)],
  [(5,0,4),(5,2,2),(5,3,0),(5,4,1)],
  [(6,0,3),(6,1,2),(6,3,1),(6,4,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem cover6: ∀ z∈(tiltTable 1 1 2),z∈ rows6 z.1:= by
  unfold tiltTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem scan6: scan rows6 ms6 order7 []= true:= by decide +kernel
private theorem listed6 {l: Match} (h: Fits (tiltTable 1 1 2) l) :
    l∈ ms6.map List.toFinset :=
  complete h cover6 scan6
/-!
## Incidence bounds

Give each used cell two slots except for singletons, which get one.
On each table the displayed set of frequent cells can cover at most twice its
size. The matching lists certify a separate per-matching bound outside it.
On the tilted table the resulting bound forces at least three four-user
cells. Their user sets must be disjoint by a pairwise incidence check.
-/

private def used (g : Group) := g.biUnion id
private def users (g : Group) (z : Cell) := g.filter fun l => z ∈ l
private def tier (g : Group) (k : ℕ) := (used g).filter fun z => (users g z).card = k

private structure Good (g : Group) : Prop where
  ten : g.card = 10
  seven : ∀ l ∈ g, l.card = 7
  cap : ∀ z ∈ used g, (users g z).card ≤ 4
  slots : 58 + (tier g 1).card ≤ 2 * (used g).card
  three : (tier g 3).card ≤ 6
  pure : ∀ z ∈ tier g 4, ∀ w ∈ tier g 4,
    Disjoint (users g z) (users g w) ∨ 3 ≤ (users g z ∩ users g w).card

variable {g : Group}

private theorem occ {z : Cell} : (users g z).card ≠ 0 ↔ z ∈ used g := by
  simp [users, used]

private theorem count_users (s : Match) :
    ∑ z ∈ s, (users g z).card = ∑ l ∈ g, (l ∩ s).card := by
  simp only [users, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← card_filter]
  congr 1
  ext z
  simp [and_comm]

private theorem bound (h : Good g) (s : Match) (k : ℕ)
    (outside : ∀ l ∈ g, (l \ s).card ≤ k) :
    2 * (used g).card ≤ (tier g 1).card + 2 * s.card + 10*k := by
  have low : ∑ z ∈ used g \ s, (users g z).card ≤ 10*k := by
    rw [count_users]
    have b : ∀ l ∈ g, (l ∩ (used g \ s)).card ≤ k := by
      intro l hl
      apply le_trans _ (outside l hl)
      apply card_le_card
      exact fun _ hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).1,
        (mem_sdiff.mp (mem_inter.mp hz).2).2⟩
    simpa [h.ten] using sum_le_sum b
  have step : ∑ _z ∈ used g, (2 : ℕ) ≤ ∑ z ∈ used g,
      ((if (users g z).card = 1 then 1 else 0) + (if z ∈ s then 2 else 0) +
        (if z ∉ s then (users g z).card else 0)) := by
    apply sum_le_sum
    intro z hz
    have p := occ.mpr hz
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
    sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    filter_mem_eq_inter, filter_notMem_eq_sdiff] at step
  have sub := card_le_card (inter_subset_right (s₁ := used g) (s₂ := s))
  unfold tier
  omega

private theorem need (h : Good g)
    (b : 2 * (used g).card ≤ (tier g 1).card + 2 * 24 + 10*1) :
    3 ≤ (tier g 4).card := by
  have total : ∑ z ∈ used g, (users g z).card = 70 := by
    rw [count_users]
    have sub (l : Match) (hl : l ∈ g) : l ⊆ used g :=
      fun z hz => mem_biUnion.mpr ⟨l,hl,hz⟩
    calc
      _ = ∑ _l ∈ g, (7 : ℕ) := sum_congr rfl (fun l hl => by
        rw [inter_eq_left.mpr (sub l hl),h.seven l hl])
      _ = _ := by simp [h.ten]
  have step : ∑ z ∈ used g, ((users g z).card +
        (if (users g z).card = 1 then 1 else 0)) ≤
      ∑ z ∈ used g, (2 + (if (users g z).card = 3 then 1 else 0) +
        2 * (if (users g z).card = 4 then 1 else 0)) := by
    apply sum_le_sum
    intro z hz
    have p := h.cap z hz
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, total,
    sum_boole, sum_boole, sum_boole, sum_const, smul_eq_mul] at step
  have th := h.three
  unfold tier at *
  norm_cast at step
  omega

private theorem too_many (h : Good g) (three : 3 ≤ (tier g 4).card)
    (pair : ∀ z ∈ tier g 4, ∀ w ∈ tier g 4, z ≠ w →
      (users g z ∩ users g w).card ≤ 2) : False := by
  have dis : Set.PairwiseDisjoint (↑(tier g 4)) (users g) := by
    intro z hz w hw ne
    exact (h.pure z hz w hw).resolve_right (by have := pair z hz w hw ne; omega)
  have sub : (tier g 4).biUnion (users g) ⊆ g := by
    intro l hl
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hz).1
  have b := card_le_card sub
  rw [card_biUnion dis, h.ten] at b
  have c : ∑ z ∈ tier g 4, (users g z).card = (tier g 4).card * 4 := by
    exact (sum_congr rfl fun z hz => (mem_filter.mp hz).2).trans (by simp [tier])
  omega

private def deck (ms : List (List Cell)) : Group := (ms.map List.toFinset).toFinset

private theorem small {ms : List (List Cell)} {s : Match}
    (h : Good g) (sub : g ⊆ deck ms)
    (cert : 2 * s.card + 10 * 3 < 58 ∧ ∀ l ∈ deck ms, (l \ s).card ≤ 3) :
    False := by
  have b := bound h s 3 (fun l hl => cert.2 l (sub hl))
  have p := h.slots
  omega

private theorem tilted {ms : List (List Cell)} {s : Match}
    (h : Good g) (sub : g ⊆ deck ms)
    (cert : s.card = 24 ∧ ∀ l ∈ deck ms, (l \ s).card ≤ 1)
    (joint : ∀ z ∈ used (deck ms), ∀ w ∈ used (deck ms), z ≠ w →
      (users (deck ms) z ∩ users (deck ms) w).card ≤ 2) :
    False := by
  have b := bound h s 1 (fun l hl => cert.2 l (sub hl))
  rw [cert.1] at b
  apply too_many h (need h b)
  have covered : tier g 4 ⊆ used (deck ms) := by
    intro z hz
    obtain ⟨l,hl,p⟩ := mem_biUnion.mp (mem_filter.mp hz).1
    exact mem_biUnion.mpr ⟨l,sub hl,p⟩
  intro z hz w hw ne
  refine le_trans (card_le_card ?_) (joint z (covered hz) w (covered hw) ne)
  exact inter_subset_inter (filter_subset_filter _ sub) (filter_subset_filter _ sub)

private theorem check_bound {ms : List (List Cell)} {freq : List Cell} {k : ℕ}
    (ok : ms.all (fun m => (m.filter fun z => z ∉ freq).length ≤ k) = true) :
    ∀ l ∈ deck ms, (l \ freq.toFinset).card ≤ k := by
  intro l hl
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  have hk := of_decide_eq_true (List.all_eq_true.mp ok m hm)
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans hk)
  intro z hz
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_toFinset.mp a, decide_eq_true (fun h => b (List.mem_toFinset.mpr h))⟩)

private def frequent2 : List Cell := [
  (0,4,4),(0,5,5),(1,1,6),(1,6,1),(2,2,6),(2,6,2),
  (4,0,4),(4,4,0),(5,0,5),(5,5,0),(6,1,1),(6,2,2)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem cert2 :
    2 * frequent2.toFinset.card + 10 * 3 < 58 ∧
    ∀ l ∈ deck ms2, (l \ frequent2.toFinset).card ≤ 3 := by
  refine ⟨by decide +kernel, check_bound ?_⟩
  decide +kernel

private def frequent3 : List Cell := [
  (0,4,4),(0,5,5),(1,2,6),(1,6,2),(2,1,6),(2,6,1),
  (4,0,4),(4,4,0),(5,0,5),(5,5,0),(6,1,2),(6,2,1)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem cert3 :
    2 * frequent3.toFinset.card + 10 * 3 < 58 ∧
    ∀ l ∈ deck ms3, (l \ frequent3.toFinset).card ≤ 3 := by
  refine ⟨by decide +kernel, check_bound ?_⟩
  decide +kernel

private def frequent4 : List Cell := [
  (0,4,5),(0,5,4),(1,2,6),(1,6,2),(2,1,6),(2,6,1),
  (3,3,3),(4,0,5),(4,5,0),(5,0,4),(5,4,0),(6,1,2),
  (6,2,1)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem cert4 :
    2 * frequent4.toFinset.card + 10 * 3 < 58 ∧
    ∀ l ∈ deck ms4, (l \ frequent4.toFinset).card ≤ 3 := by
  refine ⟨by decide +kernel, check_bound ?_⟩
  decide +kernel

private def frequent5 : List Cell := [
  (0,4,5),(0,5,4),(1,1,6),(1,6,1),(2,2,6),(2,6,2),
  (4,0,5),(4,5,0),(5,0,4),(5,4,0),(6,1,1),(6,2,2)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem cert5 :
    2 * frequent5.toFinset.card + 10 * 3 < 58 ∧
    ∀ l ∈ deck ms5, (l \ frequent5.toFinset).card ≤ 3 := by
  refine ⟨by decide +kernel, check_bound ?_⟩
  decide +kernel

private def frequent6 : List Cell := [
  (0,3,6),(0,4,5),(0,5,4),(0,6,3),(1,1,5),(1,2,6),
  (1,6,2),(2,1,6),(2,2,5),(2,5,2),(3,0,6),(3,5,0),
  (3,6,1),(4,0,5),(4,5,1),(4,6,0),(5,0,4),(5,2,2),
  (5,3,0),(5,4,1),(6,0,3),(6,1,2),(6,3,1),(6,4,0)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem cert6 :
    frequent6.toFinset.card = 24 ∧
    ∀ l ∈ deck ms6, (l \ frequent6.toFinset).card ≤ 1 := by
  refine ⟨by decide +kernel, check_bound ?_⟩
  decide +kernel
private def checked (ms : List (List Cell)) (cells : List Cell) : Bool :=
  ms.all (fun m => m.all (fun z => z ∈ cells)) &&
  cells.all fun z => cells.all fun w =>
    z == w || (ms.filter fun m => z ∈ m && w ∈ m).length ≤ 2

private theorem checked_sound {ms : List (List Cell)} {cells : List Cell}
    (h : checked ms cells = true) :
    ∀ z ∈ used (deck ms), ∀ w ∈ used (deck ms), z ≠ w →
      (users (deck ms) z ∩ users (deck ms) w).card ≤ 2 := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  have inside (z : Cell) (hz : z ∈ used (deck ms)) : z ∈ cells := by
    obtain ⟨l,hl,m⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    exact h.1 a ha z (List.mem_toFinset.mp m)
  intro z hz w hw ne
  have b := (h.2 z (inside z hz) w (inside w hw)).resolve_left ne
  refine le_trans ?_ b
  have c := List.toFinset_card_le
    ((ms.filter fun m => z ∈ m && w ∈ m).map List.toFinset)
  rw [List.length_map] at c
  refine le_trans ?_ c
  apply card_le_card
  intro l hl
  have a := mem_filter.mp (mem_inter.mp hl).1
  have d := mem_filter.mp (mem_inter.mp hl).2
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp a.1)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,by
    simp [List.mem_toFinset.mp a.2,List.mem_toFinset.mp d.2]⟩,rfl⟩)

private def cells6 : List Cell := [
  (0,3,6),(0,4,5),(0,5,4),(0,6,3),(1,1,5),(1,2,6),
  (1,3,3),(1,4,4),(1,6,2),(2,1,6),(2,2,5),(2,3,4),
  (2,4,3),(2,5,2),(3,0,6),(3,1,3),(3,2,4),(3,5,0),
  (3,6,1),(4,0,5),(4,1,4),(4,2,3),(4,5,1),(4,6,0),
  (5,0,4),(5,2,2),(5,3,0),(5,4,1),(6,0,3),(6,1,2),
  (6,3,1),(6,4,0)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem joint6 :
    ∀ z ∈ used (deck ms6), ∀ w ∈ used (deck ms6), z ≠ w →
      (users (deck ms6) z ∩ users (deck ms6) w).card ≤ 2 := by
  apply checked_sound (cells := cells6)
  decide +kernel

private theorem finish (table : Match)
    (ht : (∃ i j : ZMod 2, table = fiveTable i j) ∨ table = tiltTable 1 1 2)
    (h : Good g) (fit : ∀ l ∈ g, Fits table l) : False := by
  have bit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases ht with ⟨i,j,rfl⟩|rfl
  · rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl
    · exact small h (fun l hl => List.mem_toFinset.mpr (listed2 (fit l hl))) cert2
    · exact small h (fun l hl => List.mem_toFinset.mpr (listed3 (fit l hl))) cert3
    · exact small h (fun l hl => List.mem_toFinset.mpr (listed4 (fit l hl))) cert4
    · exact small h (fun l hl => List.mem_toFinset.mpr (listed5 (fit l hl))) cert5
  exact tilted h (fun l hl => List.mem_toFinset.mpr (listed6 (fit l hl))) cert6 joint6

end FiveSigned

open FiveSigned in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4
  intro fH fB tH tB tbl table ht g clash support users tier ten fit cap slots _ three _ _ pure _
  exact finish table ht (g := g)
    ⟨ten, fun l hl => (fit l hl).2.1, cap, slots, three, pure⟩
    (fun l hl => by
      obtain ⟨a,b,c,d,e⟩ := fit l hl
      exact ⟨a,b,c,d,e⟩)
