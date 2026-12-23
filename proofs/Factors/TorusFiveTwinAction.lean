import TorusFiveTwinCentered
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Scene q p)

theorem Scene.action (t:P) (nz : t≠0) (nt : t≠1) :
    ∃ m a b:Q, t*S.g m=1 ∧ ∀ x:Q, x≠m → S.g (a+b*x)=t*S.g x := by
  obtain ⟨m,hm⟩ := S.onto (t:=t⁻¹) ⟨inv_ne_zero nz,fun e => nt (inv_eq_one.mp e)⟩
  have missing : t*S.g m=1 := by rw [hm,mul_inv_cancel₀ nz]
  have valid (x:Q) (hx : x≠m) : t*S.g x≠1 :=
    fun e => hx (S.inj (mul_left_cancel₀ nz (e.trans missing.symm)))
  have find (x:Q) : ∃ i:Q, x≠m → S.g i=t*S.g x := by
    by_cases xm : x=m
    · exact ⟨0,fun h => (h xm).elim⟩
    obtain ⟨i,hi⟩ := S.onto (t:=t*S.g x) ⟨mul_ne_zero nz (S.ok x).1,valid x xm⟩
    exact ⟨i,fun _ => hi⟩
  choose I hI using find
  obtain ⟨A,B,C,D,k,an,kn,E⟩ := S.centered
  let f (x:Q) := D-k*I x
  have plus : Partial m (fun x => A*x^2+B*x+C+f x) := by
    intro i j l hi hj hl
    dsimp only [f]
    rw [←(E (I i) i).1,←(E (I j) j).1,←(E (I l) l).1,hI i hi,hI j hj,hI l hl]
    exact S.arcs t nz false i j l (valid i hi) (valid j hj) (valid l hl)
  have minus : Partial m (fun x => A*x^2+B*x+C-f x) := by
    intro i j l hi hj hl
    dsimp only [f]
    rw [←(E (I i) i).2,←(E (I j) j).2,←(E (I l) l).2,hI i hi,hI j hj,hI l hl]
    exact S.arcs t nz true i j l (valid i hi) (valid j hj) (valid l hl)
  have inj (i j:Q) (hi : i≠m) (hj : j≠m) (e : f i=f j) : i=j := by
    have ij : I i=I j := mul_left_cancel₀ kn (by unfold f at e;linear_combination -e)
    apply S.inj
    apply mul_left_cancel₀ nz
    rw [←hI i hi,←hI j hj,ij]
  obtain ⟨r,s,lin⟩ := reflect (f:=f) (b:=B) (c:=C) (by have := S.big;omega) an plus minus inj
  refine ⟨m,(D-r)/k,-s/k,missing,?_⟩
  intro x hx
  have idn : (D-r)/k+ -s/k*x=I x := by
    apply mul_right_cancel₀ kn
    rw [add_mul,div_mul_cancel₀ _ kn, mul_right_comm (-s/k) x k,div_mul_cancel₀ _ kn]
    have g := lin x hx
    unfold f at g
    linear_combination g
  rw [idn,hI x hx]

#print axioms Scene.action
end Torus.Mirror
