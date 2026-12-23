import TorusFiveCrossPair
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

structure Stage (c k q p:ℕ) (f:I→Point) : Prop where
  small : c.Prime
  large : 43≤q
  order : q<p
  size : Mirror.Spin.threshold (2*c)≤q
  left : (q*q^2).Coprime (c*c^k)
  right : (q*c*(q^2*c^k)).Coprime (p*p^2)
  cap : Uniform (q*c*p) (q^2*c^k*p^2) f

variable (h:Stage c k q p f)
include h

omit [Fact p.Prime] [Fact q.Prime] in
theorem Stage.minor : (c*c^k).Coprime (p*p^2) :=
  h.right.of_dvd_left (by rw [mul_mul_mul_comm]; exact dvd_mul_left _ _)

theorem Stage.board (x:C) :
    Grid q p (fun i:portion f x=>f i.val) := by
  have H:=h.cap
  rw [mul_right_comm q c p,mul_right_comm (q^2) (c^k) (p^2)] at H
  have cp:(q*p*(q^2*p^2)).Coprime (c*c^k):=by
    rw [mul_mul_mul_comm]
    exact h.left.mul_left h.minor.symm
  have w:=H.slice cp (Nat.mul_pos (Tree.prime q).pos (Tree.prime p).pos) h.small.pos x
  have co:=(Nat.coprime_primes (Tree.prime q) (Tree.prime p)).mpr h.order.ne
  have t:=co.mul_right (co.pow_right 2)
  have := h.large
  have := h.order
  exact ⟨by omega,by omega,w.1,fun i j k ij ik jk L R =>
    w.2 i j k ij ik jk ((Torus.split (t.mul_left (t.pow_left 2)) _ _ _).mpr ⟨L,R⟩)⟩

theorem Stage.read (x:col c (f j)=col c (f i)) (e:low p (f i)=low p (f j)) :
    col q (f i)=col q (f j) ∧ low q (f i)=low q (f j) := by
  let a:portion f (col c (f i)):=⟨i,part.mpr rfl⟩
  let b:portion f (col c (f i)):=⟨j,part.mpr x⟩
  exact (h.board _).read h.large h.order (i:=a) (j:=b) e

theorem Stage.move (i:I) (u:Q) (v:P) :
    ∃j:I,col c (f j)=col c (f i) ∧ col q (f j)=u ∧
      low q (f j)=low q (f i) ∧ col p (f j)=v := by
  let a:portion f (col c (f i)):=⟨i,part.mpr rfl⟩
  have H:=h.board (col c (f i))
  obtain ⟨j,s,e,w⟩:=H.at_common (H.universal h.large h.order a) u v
  exact ⟨j.val,part.mp j.property,s,e,w⟩

#print axioms Stage.move

end
end Torus.Transversal
