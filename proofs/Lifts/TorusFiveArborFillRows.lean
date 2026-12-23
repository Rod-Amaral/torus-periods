import TorusPlane
import TorusFiveArborFillOdd
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


noncomputable def occupied (p:ℕ) (f:ι→Point) (V:Finset ι) :=
  V.image (fun i=>(↑(f i).2:ZMod p))

theorem Works.occupied (hp:p.Prime) (R:Works p k d) (A:Abundant p k d f V) :
    (Fill.occupied p f V).card≤k:=by
  let S:=Fill.occupied p f V
  have K (z:ZMod p) (L:z∈S):∃i∈V,(↑(f i).2:ZMod p)=z:=mem_image.mp L
  let u:=fun y:ℤ=> if L:(y:ZMod p)∈S then (f (K _ L).choose).1 else 0
  have T:Local p u:=by
    intro m D x y E
    rcases (Nat.dvd_prime hp).mp D with M|M
    · subst m;simp [Int.modEq_iff_dvd]
    subst m
    have B:=(ZMod.intCast_eq_intCast_iff x y p).mpr E
    have Q:u x=u y:=by unfold u;rw [B]
    rw [Q]
  have Q:S⊆Fill.occupied p f (pick p u f V):=by
    intro z Z
    let i:=(K z Z).choose
    have J:i∈V ∧ (↑(f i).2:ZMod p)=z:=(K z Z).choose_spec
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨J.1,?_⟩,J.2⟩
    unfold u
    rw [J.2,dite_eq_left Z]
  exact (card_le_card Q).trans (card_image_le.trans (R.non_linear hp.pos A T))

theorem horizontal (hp:p.Prime) [Fintype ι] (A:Cap p p f) :
    Fintype.card ι ≤ (occupied p f univ).card*2:=by
  let _:NeZero p:=⟨hp.ne_zero⟩
  let g:=fun i=>((f i).2,(f i).1)
  have C:Cap p p g:=by
    intro i j l ij il jl H
    obtain ⟨x,y,u,v,M,N,K,L⟩:=H
    exact A i j l ij il jl ⟨x,y,v,u,N,M,L,K⟩
  let h:=fun i=>(↑(f i).2:ZMod p)
  have D (z:ZMod p) : (univ.filter fun i=>h i=z).card≤2:=by
    apply le_trans _ (Near.fromCap hp.pos C 0 z.val)
    apply card_le_card
    intro i I
    refine mem_filter.mpr ⟨mem_univ i,?_⟩
    change (f i).2 ≡ 0*(f i).1+z.val [ZMOD p]
    rw [zero_mul,zero_add,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact (mem_filter.mp I).2
  have T:=sum_le_sum (s:=occupied p f univ) (fun z _=>D z)
  rw [sum_card_fiberwise_eq_card_filter _ _ h,sum_const,smul_eq_mul] at T
  have E:univ.filter (fun i=>h i∈occupied p f univ)=univ:=
    filter_true_of_mem fun _ I=>mem_image_of_mem h I
  rwa [E,card_univ] at T

theorem oval (hp:p.Prime) (L:3<p) : ¬Works p 2 (p-1) := by
  intro A
  have K:=tau_spec hp.pos hp.pos
  rw [Torus.plane p hp (by omega)] at K
  obtain ⟨f,H⟩:=K
  have B:Abundant p 2 (p-1) f univ:=⟨Near.fromCap hp.pos H,
    by rw [card_univ,Fintype.card_fin];omega⟩
  have C:=A.occupied hp B
  have J:=horizontal hp H
  rw [Fintype.card_fin] at J
  omega

end Torus.Projection.Energy.Fill
