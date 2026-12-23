import TorusFiveDuplexFamily
namespace Torus.Duplex
open Digits Mix Ovals
variable {U V:Type} {a b d u v:ℕ}

theorem assembly (w:Bin U V a) (e:Tri U V b) :
    ∃ f : (U ⊕ V) × Cell → Point, Represents 6 (2^a*3^(b+1)) f := by
  have cop : Nat.Coprime 2 3 := by decide
  have co : (2*2^a).Coprime (3*3^(b+1)) :=
    (cop.mul_left (cop.pow_left a)).mul_right ((cop.mul_left (cop.pow_left a)).pow_right _)
  have lift (i:(U ⊕ V) × Cell) := glue co (one w i.1 i.2) (two e i.1 i.2)
  refine ⟨fun i => Classical.choose (lift i),?_⟩
  intro i j k L ij ik jk
  obtain ⟨ia,ib,ic,id⟩ := Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩ := Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩ := Classical.choose_spec (lift k)
  obtain ⟨L₁,L₂⟩ := (split co _ _ _).mp L
  have A := flat (line_congr ia ib ja jb ka kb L₁)
  have B := flat (line_congr ic id jc jd kc kd L₂)
  exact ⟨avoid_label i j k A B ij ik jk,
    (avoid_label k i j A.rotate.rotate B.rotate.rotate ik.symm jk.symm ij).symm,
    avoid_label j k i A.rotate B.rotate jk ij.symm ik.symm⟩

theorem allocate (hw:u*2+v≤2^a) (he:u+v*2≤3^b) :
    Labels 6 (2^a*3^(b+1)) (u+v) := by
  obtain ⟨w⟩ : Nonempty (Bin (Fin u) (Fin v) a) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hw
  obtain ⟨e⟩ : Nonempty (Tri (Fin u) (Fin v) b) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using he
  exact (label_iff (by simp : Fintype.card (Fin u ⊕ Fin v)=u+v)
    (by decide : Fintype.card Cell=6)).mpr (assembly w e)

theorem supply (hw:d≤2^a) (he:d≤3^b) (total:3*d≤2^a+3^b) :
    Labels 6 (2^a*3^(b+1)) d := by
  let u := 2*d-3^b
  have s : u≤d := by unfold u; omega
  have t := allocate (u:=u) (v:=d-u) (a:=a) (b:=b) (by unfold u;omega) (by unfold u;omega)
  rwa [Nat.add_sub_of_le s] at t

#print axioms assembly
#print axioms supply
end Torus.Duplex
