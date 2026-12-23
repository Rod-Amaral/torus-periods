import TorusFiveArborOrbitRayTrioFlat
namespace Torus.Duplex.Trio
open Digits Ovals Mix Finset
open Triad (Scheme B C Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


noncomputable def dye:Tone q c 0 0 → Triad.Tone q (2*c) 0
  | .solid n _=>Fin.elim0 n
  | .free n=>Fin.elim0 n
  | .calm e d=>.calm (idx e) d
  | .focus e x=>.focus (idx e) x
  | .rest h d=>.rest (idx (h,0)) ⟨d.val,d.property.1,d.property.2.1⟩

theorem dye_inj:Function.Injective (dye (q:=q) (c:=c)):=by
  intro i j H
  cases i <;> cases j
  all_goals try exact Fin.elim0 (by assumption)
  all_goals simp [dye,idx_inj.eq_iff] at H ⊢
  all_goals try exact H
  exact ⟨H.1,Subtype.ext H.2⟩

def shade_split:Tone q c r s→((Fin r×ZMod q) ⊕ Fin s) ⊕ Tone q c 0 0
  | .solid n u=>.inl (.inl (n,u))
  | .free n=>.inl (.inr n)
  | .focus e x=>.inr (.focus e x)
  | .rest e d=>.inr (.rest e d)
  | .calm e d=>.inr (.calm e d)

theorem shade_inj:Function.Injective (shade_split (q:=q) (c:=c) (r:=r) (s:=s)):=by
  intro i j H
  cases i <;> cases j <;> simp [shade_split] at H ⊢ <;> exact H

structure West (q c r s a:ℕ) [Fact q.Prime] [Scheme q] where
  use:Tone q c r s ↪ Fin (2^(a+2))
  colour:∀t:Tone q c r s,∀x:B,shade t=some x → (use t).val%2=x.val
  link:∀e:Bank c,∀x y:C,(use (.focus e x)).val≡(use (.focus e y)).val [MOD 2^a]
  close:∀e:Bank c,∀x y:C,x.val%2=y.val%2 →
    (use (.focus e x)).val≡(use (.focus e y)).val [MOD 2^(a+1)]

theorem paired (m b r s:ℕ) (H:r%2=s%2):
    b+m*r≡b+m*s [MOD m*2]:=by
  have E: r≡s [MOD 2]:=H
  exact (E.mul_left' m).add_left b

theorem west_room (H:q*r+s+cost q*c≤2^(a+2)) (J:4*(q*(2*c))≤2^a):
    Nonempty (West q c r s a):=by
  let f:Tone q c 0 0 ↪ Fin (2^(a+2)):=
    ⟨fun i=>⟨Triad.paint a (dye i),Triad.paint_lt J _⟩,
      fun _ _ h=>dye_inj (Triad.paint_inj J (congrArg Fin.val h))⟩
  obtain ⟨g,G⟩:=Loom.supplement (α:=(Fin r×ZMod q) ⊕ Fin s)
    (by simpa [ZMod.card,tones,mul_comm] using H) f
  refine ⟨⟨(⟨shade_split,shade_inj⟩:Tone q c r s ↪ _).trans g,?_,?_,?_⟩⟩
  · intro t x E
    change (g (shade_split t)).val%2=x.val
    cases t with
    | solid | free=>contradiction
    | calm e d=>simp [shade] at E;subst x;rw [shade_split,G];simp [f,dye,Triad.paint,Nat.add_mod]
    | rest e d=>simp [shade] at E;subst x;rw [shade_split,G];simp [f,dye,Triad.paint]
    | focus e y=>simp [shade] at E;subst x;rw [shade_split,G];exact Triad.paint_even (q:=q) J (idx e) y
  · intro e x y
    change (g (.inr (.focus e x))).val≡(g (.inr (.focus e y))).val [MOD 2^a]
    rw [G,G]
    simp [f,dye,Triad.paint,Nat.ModEq,Nat.add_mul_mod_self_left]
  intro e x y V
  change (g (.inr (.focus e x))).val≡(g (.inr (.focus e y))).val [MOD 2^(a+1)]
  rw [G,G,pow_succ]
  exact paired _ _ _ _ V

end Torus.Duplex.Trio
