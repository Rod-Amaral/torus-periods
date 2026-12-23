import TorusFiveStripAverage
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Sheet q p f)

theorem Grid.limit (h : Grid q p f) {J : Type} [Fintype J] (g : J→I)
    (inj : Function.Injective g) {u : Q} {z : P}
    (gu : ∀ i, low q (f (g i))=u) (gz : ∀ i, low p (f (g i))=z)
    (line : ∀ i j k, det (cell q (f (g i))) (cell q (f (g j))) (cell q (f (g k)))=0) :
    Fintype.card J ≤ p+1 := by
  let e := (Fintype.equivFin J).symm
  have cap : HasCap p p (Fintype.card J) := by
    refine ⟨fun i => Paired.reduce p (f (g (e i))),?_⟩
    intro i j k ij ik jk L
    exact h.avoid _ _ _ (inj.ne (e.injective.ne ij)) (inj.ne (e.injective.ne ik))
      (inj.ne (e.injective.ne jk))
      (restore ((gu _).trans (gu _).symm) ((gu _).trans (gu _).symm) (line _ _ _))
      (Paired.restore ((gz _).trans (gz _).symm) ((gz _).trans (gz _).symm) L)
  rw [←plane p (Tree.prime p) h.right]
  exact le_tau (Tree.prime p).pos cap

omit [Fintype I] [Fact p.Prime] [Fact q.Prime] in
theorem Sheet.inj : Function.Injective (fun w : Q × P => S.key w.1 w.2) := by
  intro i j e
  exact Prod.ext (by simpa only [S.x] using congrArg (fun a => col q (f a)) e)
    (by simpa only [S.r] using congrArg (fun a => col p (f a)) e)

theorem Sheet.rigid (h : Grid q p f) (ne : q≠p) : S.out.card ≤ 2 := by
  by_contra! many
  obtain ⟨a,b,ab,ha,hb⟩ := S.twice
  let g : Bool → Q := fun v => if v then a else b
  have gi : Function.Injective g := by
    intro i j
    cases i <;> cases j <;> simp [g,ab,Ne.symm ab]
  have z (i) : S.tag (g i)=S.z := by cases i <;> simp [g,ha,hb]
  let w (i : Bool × P) := S.key (g i.1) i.2
  have inj : Function.Injective w := by
    intro i j e
    have eq := S.inj (a₁:=(g i.1,i.2)) (a₂:=(g j.1,j.2)) e
    exact Prod.ext (gi (congrArg Prod.fst eq)) (by have e₂ := congrArg Prod.snd eq;exact e₂)
  have by_first (i : Bool × P) : cell q (f (w i))=cell q (f (S.key (g i.1) 0)) :=
    Prod.ext ((S.x _ _).trans (S.x _ _).symm) (S.freeze h ne many (z _) _)
  have line (i j k : Bool × P) :
      det (cell q (f (w i))) (cell q (f (w j))) (cell q (f (w k)))=0 := by
    rw [by_first,by_first,by_first]
    cases i.1 <;> cases j.1 <;> cases k.1 <;> simp only [det] <;> ring
  have bnd := h.limit w inj (u:=S.u) (z:=S.z) (fun _ => S.y _ _)
    (fun _ => (S.val _ _).trans (z _)) line
  rw [Fintype.card_prod,Fintype.card_bool,ZMod.card] at bnd
  have := h.right
  omega

#print axioms Sheet.rigid
end Torus.Strips
