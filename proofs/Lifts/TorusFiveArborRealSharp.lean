import TorusFiveArborRealTriangle
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

open Torus.Compression.Pivot.Majority.Rays.Fan
open Offset Offset.Pool Offset.Pool.Full Offset.Pool.Full.Threshold
variable {i j : ι} {g:ι→Point}

open Torus.Pencil Torus.Compression.SectionLine.Lift Offset.Pool.Full.Threshold.Example
variable {Z : ℕ→ℤ}

def Breach (m n d:ℕ) :=
  ∃(α:Type) (_:Fintype α) (F:α→Point), Cap m n F ∧ Fintype.card α+d=2*m ∧
    ∃u, Local m u ∧ 2<(pick m u F univ).card

theorem sharp (hp:p.Prime) (ha:2≤a):
    Breach (p^a) (p^(a+heightIndex p a)) (edge p a):=by
  let _:Fact p.Prime:=⟨hp⟩
  let h:=a/2
  let r:=a-a/2
  have H:0<h:=by unfold h;omega
  have R:0<r:=by unfold r;omega
  have B:h+r=a:=by unfold r h;omega
  have K:0<a:=by omega
  obtain ⟨z,Z⟩:=Pencil.attained p K
  have O:=layout (p:=p) H R B
  refine ⟨grid p a h r,inferInstance,_,O.cap Z K (Pencil.index_le p K),?_,
    step p,step_local hp _,selected hp K H R z⟩
  have T:=Example.total (p:=p) H B
  rw [Fintype.card_coe,edge]
  change _+(p^h+p^r-2)=_
  have:=big (p:=p) H
  omega

open Box Box.Cycle Box.Cycle.Pattern

theorem pair_safe (A:Pair m f V) {u:ℤ→ℤ} (L:Local m u) : (pick m u f V).card≤2:=by
  obtain ⟨S,T,R,W⟩:=A
  have X:=R _ L
  have Y:=W _ L
  rw [pick,card_filter] at X Y ⊢
  have J:=sum_sdiff T (f:=fun i=>if (f i).1≡u (f i).2 [ZMOD m] then 1 else (0:ℕ))
  omega

theorem Breach.no_pair (A:Breach m n d):
    ∃(α:Type) (_:Fintype α) (F:α→Point), Cap m n F ∧ Fintype.card α+d=2*m ∧
      ¬Pair m F univ:=by
  obtain ⟨α,I,F,H,J,u,L,T⟩:=A
  exact ⟨α,I,F,H,J,fun K=>T.not_ge (pair_safe K L)⟩

end Genuine

end Torus.Projection.Energy.Fill
