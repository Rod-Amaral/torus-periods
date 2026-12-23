import TorusFiveKraftLift
namespace Torus.Pencil.Coding
open Finset Torus.Tree Torus.Square
variable {p a n A N : ℕ} [Fact p.Prime] {z Z : ℕ → ℤ}

variable {x y d t:ℕ} {r:ZMod p}

theorem integral_load (h:Lip p z) (x:ℕ) (r:ZMod p):p^a∣load (a+1) 0 r z x:=by
  induction a generalizing x z with
  | zero=>simp
  | succ a ih=>
    rw [←put_self p x,unit_step h]
    apply dvd_add (dvd_mul_left _ _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (Lip.sub h _) _)

def Secant (p a t:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∃y<p^a, partner p a 0 t z x y

theorem uniform (h:Feasible p (a+1) n z) (hx:x<p^(a+1)) (nr:r≠0) (ht:t<p^a):
    Secant p (a+1) (put r t) z x ↔ load (a+1) 0 r z x=p^a:=by
  refine ⟨?_,fun H=>all_lifts h hx nr H ht⟩
  rintro ⟨y,Y,H⟩
  exact le_antisymm (load_any h.free hx nr) (Nat.le_of_dvd (in_direction hx Y H)
    (integral_load h.lip _ _))

theorem uniform_all (h:Feasible p (a+1) n z) (hx:x<p^(a+1)) (nt:(t:ZMod p)≠0) (ht:t<p^(a+1)):
    Secant p (a+1) t z x ↔ load (a+1) 0 (t:ZMod p) z x=p^a:=by
  have E:=uniform h hx nt (t:=t/p) (by rwa [Nat.div_lt_iff_lt_mul (prime p).pos,←pow_succ])
  rwa [put_self] at E

theorem one_third (h:Feasible 3 (a+2) (2*(a+2)+1) z) (nt:(t:F)≠0) (ht:t<3^(a+2)):
    {x∈range (3^(a+2))|load (a+2) 0 (t:F) z x=3^(a+1)}.card=2*3^(a+1) ∧
    ∀ x<3^(a+2), Secant 3 (a+2) t z x ↔ load (a+2) 0 (t:F) z x=3^(a+1):=by
  refine ⟨?_,fun x hx=>uniform_all h hx nt ht⟩
  have L:(t:F)=1 ∨ (t:F)=2 := (by decide:∀r:F,r≠0→ r=1 ∨ r=2) _ nt
  have V:0<3^(a+1):=by positivity
  rw [card_filter]
  rcases L with E|E
  · rw [E]
    have J:=distribution h (fun u _=>if u=3^(a+1) then 1 else 0)
    unfold Law at J
    simpa only [ite_eq_left rfl,↓reduceIte,ite_eq_right V.ne,add_zero,one_add_one_eq_two,mul_comm _ 2] using J
  · rw [E]
    have J:=distribution h (fun _ v=>if v=3^(a+1) then 1 else 0)
    unfold Law at J
    simpa only [ite_eq_left rfl,↓reduceIte,ite_eq_right V.ne,zero_add,one_add_one_eq_two,mul_comm _ 2] using J

#print axioms uniform_all
#print axioms one_third

end Torus.Pencil.Coding
