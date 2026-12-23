import TorusFiveChordGenerate
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D:Polynomial (ZMod p)} {u:ℕ}

theorem estimate (hd:D.natDegree≤4) (o:Oblique D) (odd:2*m+1=p) (pm:0<m)
    (room:2*a+4<p) (s:b<p) (lt:k<p) (gap:(a+4*k+b+1)*k<a*b+a*b)
    (S:Finset F) (e:∀ x∈S,(eval x D)^m=1) :
    S.card*k≤a+(b+2)*p := by
  obtain ⟨A,B,U,V,ha,hb,hu,hv,ne,z⟩:=generate hd m gap
  have g : aux D m A B - aux D m U V ≠ 0 := by
    rw [←aux_sub]
    intro h
    obtain ⟨x,y⟩:=aux_zero (ha.diff hu) (hb.diff hv) hd room s o odd h
    exact ne ⟨sub_eq_zero.mp x,sub_eq_zero.mp y⟩
  apply (weighted_roots S g (fun x h=>matched lt z pm x (e x h))).trans
  rw [←aux_sub]
  exact aux_degree (ha.diff hu) (hb.diff hv) hd odd

theorem stepanov (hd:D.natDegree≤4) (o:Oblique D) (odd:2*m+1=p)
    (hu:1≤u) (size:41*u^2≤p) (S:Finset F) (e:∀ x∈S,(eval x D)^m=1) :
    2*u*S.card≤(u+4)*p := by
  let k:=2*u-1
  have e1:k+1=2*u:=by unfold k;omega
  have pm:0<m:=by nlinarith
  have room:2*(18*u^2)+4<p:=by nlinarith
  have s:u<p:=by nlinarith
  have lt:k<p:=by nlinarith
  have gap:(18*u^2+4*k+u+1)*k<18*u^2*u+18*u^2*u:=by
    nlinarith [congrArg (fun y:ℕ=>18*u^2*y) e1]
  have low:=estimate hd o odd pm room s lt gap S e
  have hi:=card_le_univ S
  rw [ZMod.card] at hi
  rw [←e1,add_mul,one_mul,mul_comm k]
  nlinarith

#print axioms stepanov
end
end Torus.Chord
