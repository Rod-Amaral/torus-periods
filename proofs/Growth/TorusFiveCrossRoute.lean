import TorusFiveCrossCouple
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

local notation "T" => ZMod 3
local notation "Short" => p+2*(3^(k+2)/p)<4*q
variable {F G H:ZMod p→I} {t:ZMod q}

omit [Fact p.Prime] [Fact q.Prime] in
theorem reach_col (h:Uniform 3 n f) (i:I) (x:T) :
    ∃v:I,col 3 (f v)=x ∧ low 3 (f v)=low 3 (f i) := by
  let e:=(Fintype.equivFinOfCardEq h.1).symm
  have B:Cap (3^1) n (f ∘ e):=fun _ _ _ a b d=>
    h.2 _ _ _ (e.injective.ne a) (e.injective.ne b) (e.injective.ne d)
  obtain ⟨j,rfl⟩:=e.surjective i
  obtain ⟨v,u,w⟩:=Shear.match_row (Tree.prime 3) B j x.val (by decide:0<1) (by simp)
  simp only [pow_one] at u w
  refine ⟨e v,?_,?_⟩
  · rw [← ZMod.natCast_zmod_val x,←Int.cast_natCast, col, ZMod.intCast_eq_intCast_iff]
    exact (Int.modEq_iff_dvd.mpr u).symm
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_iff_dvd.mpr w).symm

variable (h:Stage 3 (k+2) q p f)
include h

theorem Stage.reach (i:I) (x:T) (t:Q) :
    ∃u:I,col 3 (f u)=x ∧ low 3 (f u)=low 3 (f i) ∧ readout t (f u)=readout t (f i) := by
  let w:=readout t (f i)
  let a:panel f t w:=⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let G:=fun i:panel f t w=>f i.val
  let b:portion G (col p (f i)):=⟨a,part.mpr rfl⟩
  obtain ⟨v,e,r⟩:=reach_col ((h.qsection t w).slice h.minor h.small.pos
    (Tree.prime p).pos (col p (f i))) b x
  exact ⟨v.val.val,e,r,(mem_filter.mp v.val.property).2⟩

theorem Stage.outside (short:Short) (high:7*3^k<3*p)
    (ij:col 3 (f i)≠col 3 (f j)) (l:low p (f i)=low p (f j))
    (x:T) (ix:col 3 (f i)≠x) (jx:col 3 (f j)≠x) :
    ∃u:I,col 3 (f u)=x ∧ low 3 (f u)=low 3 (f i) ∧
      (∀v:I,low p (f v)=low p (f u)→col 3 (f v)=x) ∧
      ∃t:Q,readout t (f j)=readout t (f i) ∧ readout t (f u)=readout t (f i) := by
  have d:low q (f i)≠low q (f j):=fun e=>ij (h.disjoint (by decide) short e)
  let t:=(col q (f i)-col q (f j))/(low q (f i)-low q (f j))
  have e:readout t (f j)=readout t (f i):=by
    have v:t*(low q (f i)-low q (f j))=col q (f i)-col q (f j):=
      div_mul_cancel₀ _ (sub_ne_zero.mpr d)
    unfold readout
    linear_combination v
  obtain ⟨u,e1,e2,e3⟩:=h.reach i x t
  have E:=h.exclusive short high ij (by rwa [e1]) (by rwa [e1]) l e e3 e2
  exact ⟨u,e1,e2,fun v eq=>(E v eq).trans e1,t,e,e3⟩

#print axioms Stage.outside

end
end Torus.Transversal
