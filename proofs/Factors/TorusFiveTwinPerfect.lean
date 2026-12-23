import TorusFiveTwinDetect
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (T : Twin q p f)

theorem Twin.perfect : T.S.indices.image (fun i => cell q (f i))=univ := by
  obtain ⟨_,_,count,near⟩ := T.count
  rw [←count] at near
  exact eq_univ_of_forall (fun b => by_contra fun no =>
    detect b no count near T.big (fun _ size => T.probe b size))

theorem Twin.uniqueY {r s : P} (hr : r∈T.S.main) (hs : s∈T.S.main)
    (x : Q) (eq : T.Y r x=T.Y s x) : r=s := by
  have inj := (card_image_iff (s:=T.S.indices) (f:=fun i => cell q (f i))).mp
    (by rw [T.perfect,T.count.2.2.1];simp [XY,ZMod.card])
  have same := inj (T.member hr x) (T.member hs x) (Prod.ext
    ((T.S.r _ _).trans (T.S.r _ _).symm) eq)
  exact (T.S.x _ _).symm.trans ((congrArg (fun i => col p (f i)) same).trans (T.S.x _ _))

theorem Twin.tall (L : Q × Q) : q≤(stripe f T.S.indices L).card := by
  have sub : graphLine L ⊆ (stripe f T.S.indices L).image (fun i => cell q (f i)) := by
    intro w hw
    have mem : w∈T.S.indices.image (fun i => cell q (f i)) := by rw [T.perfect];simp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,graphLine_eq.mp hw⟩,rfl⟩
  have le := (card_le_card sub).trans card_image_le
  rwa [graphLine_size] at le

theorem Twin.uniqueZ {r : P} (hr : r∈T.S.main) {x y : Q}
    (eq : T.Z x r=T.Z y r) : x=y := by
  have a : Family f T.S.indices T.S.u T.S.z := T.S.family
  have point : cell p (f (T.S.key r x))=cell p (f (T.S.key r y)) :=
    Prod.ext ((T.S.x _ _).trans (T.S.x _ _).symm) eq
  by_contra ne
  have diff : T.S.key r x≠T.S.key r y := fun e => ne ((T.S.r _ _).symm.trans
    ((congrArg (fun i => col q (f i)) e).trans (T.S.r _ _)))
  obtain ⟨L,li,lj⟩ := a.meet T.grid.swap (T.member hr x) (T.member hr y) point diff
  have le := (card_le_card (a.exclusive T.grid.swap li lj point diff)).trans card_le_two
  exact T.grid.left.not_ge ((T.tall L).trans le)

#print axioms Twin.perfect
#print axioms Twin.uniqueZ
end Torus.Strips
