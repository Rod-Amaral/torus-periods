import TorusFiveChainGridTrim
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {i j k p q v:I23}

def finalList:List (ℕ×ℕ) :=
  [(right3,soft)]++List.replicate 2 (act1,soft)++List.replicate 2 (act0,soft)++
  List.replicate 2 (act3,soft)++[(act2,soft)]

theorem finish_agenda (A:Quad B 0 0) (C:Quad B 0 2) (D:Quad B 1 2)
    (hi:i∈B.part 0 0) (hj:j∈B.part 1 2) (hk:k∈B.part 0 2)
    (hp:p∈B.part 0 0) (hq:q∈B.part 0 2) (hv:v∈B.part 1 2)
    (ip:i≠p) (kq:k≠q) (jv:j≠v)
    (x:B.x v%16=9) (y:B.y v%16=2) :
    ∃l, Agenda B false 0 finalList l ∧
      ∀u∈l,u≠i ∧ u≠j ∧ u≠k ∧ u≠p ∧ u≠q:=by
  have E:3≤(B.part 1 (2-0)).card:=by rw [sub_zero,D.four];decide
  obtain ⟨r,H,J⟩:=Agenda.batch .nil B.records.2.2.1 (fun _ z=>fresh_soft E z) (by simp)
    1 (B.part 1 0) (Subset.refl _) (by have z:=D.neighbors;norm_num at z;omega)
  have R:∀u∈r,u∈B.part 1 0:=fun u h=>(J _ h).resolve_right (by simp)
  obtain ⟨d,a,b⟩:=D.trim B.records.2.2.2 hj hv jv H (by
    intro u hu e;have t:=R _ hu;rw [B.part_mem] at t e;omega)
  have dmem:∀u∈d,(u∈B.part 1 2 ∧ u≠j ∧ u≠v) ∨ u∈B.part 1 0:=
    fun u h=>(b _ h).imp_right (R _)
  obtain ⟨s,a1,b1⟩:=A.trim B.records.1 hi hp ip a (by
    intro u hu e;have t:=dmem _ hu;simp only [B.part_mem] at t e;omega)
  obtain ⟨w,a2,b2⟩:=C.trim B.records.2.1 hk hq kq a1 (by
    intro u hu e;rw [B.part_mem] at e
    rcases b1 _ hu with f|f
    · rw [B.part_mem] at f;omega
    have t:=dmem _ f;simp only [B.part_mem] at t;omega)
  have mem:∀u∈w,(u∈B.part 0 2 ∧ u≠k ∧ u≠q) ∨ (u∈B.part 0 0 ∧ u≠i ∧ u≠p) ∨
      (u∈B.part 1 2 ∧ u≠j ∧ u≠v) ∨ u∈B.part 1 0:=
    fun u h=>(b2 _ h).imp_right (fun g=>(b1 _ g).imp_right (dmem _))
  have pure:∀u∈w,right3.testBit (B.key u)=false:=by
    intro u h
    by_contra e;simp only [Bool.not_eq_false,B.flag] at e
    have z:u∈B.part 1 2:=by rw [B.part_mem];omega
    have t:=mem _ h
    have n:u≠v:=by rw [B.part_mem] at z;simp only [B.part_mem] at t;grind
    exact (B.none_long z hv D.neighbors n).1 (e.1.trans x.symm)
  obtain ⟨live,go⟩:=fresh_soft D.neighbors hv
  have f:=(B.flag v).mpr ⟨x,y⟩
  have odd:∀u∈B.band 1,right3.testBit (B.key u)=false:=by
    intro u hu;rw [B.band_mem] at hu
    by_contra e;simp only [Bool.not_eq_false,B.flag] at e;omega
  refine ⟨v::w,.cons live go f (fun g=>Bool.false_ne_true ((pure _ g).symm.trans f))
    (fun u h=>.inl (pure _ h)) odd a2,?_⟩
  intro u hu
  have t:=(List.mem_cons.mp hu).imp_right (mem _)
  simp only [B.part_mem] at hi hj hk hp hq hv t
  rcases t with rfl|t
  · grind
  grind

#print axioms finish_agenda
end

end Torus.Chain
