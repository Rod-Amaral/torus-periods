import TorusFiveCrossMotion
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

variable (h:Stage c k q p f)
include h


theorem Stage.wide (ne:col c (f i)≠col c (f u)) (l:low q (f i)=low q (f u))
    (x:col c (f j)=col c (f i)) (y:low q (f j)=low q (f i))
    (z:low (c^k) (f j)=low (c^k) (f i)) : col q (f j)=col q (f i) := by
  by_contra v
  have g:low p (f i)≠low p (f j):=fun e=>v (h.read x e).1.symm
  let t:=(col p (f i)-col p (f j))/(low p (f i)-low p (f j))
  let w:=readout t (f i)
  have e:readout t (f j)=w:=by
    have d:t*(low p (f i)-low p (f j))=col p (f i)-col p (f j):=
      div_mul_cancel₀ _ (sub_ne_zero.mpr g)
    unfold w readout
    linear_combination d
  obtain ⟨r,m,b,d⟩:=h.hit u t w
  let a:panel f t w:=⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let j':panel f t w:=⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  let r':panel f t w:=⟨r,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  let G:=fun i:panel f t w=>f i.val
  have h0:Uniform (1*c*q) (1*c^k*q^2) G:=by
    rw [one_mul,one_mul,mul_comm c q,mul_comm (c^k)]
    exact full h.cap h.right (Nat.mul_pos (Tree.prime q).pos h.small.pos) (Tree.prime p).pos t w
  have co:(1*c*(1*c^k)).Coprime (q*q^2):=by simpa using h.left.symm
  have F:2<q:=lt_of_lt_of_le (by decide) h.large
  apply v
  exact row_inj h.small Nat.one_pos (rigid_one F) h0 co (by simp) h.size
    (i:=a) (j:=j') (u:=r') (l.trans b.symm)
    (by rw [one_mul];exact fun e=>ne (e.trans m)) (by rw [one_mul];exact x) y z

#print axioms Stage.wide

end
end Torus.Transversal
