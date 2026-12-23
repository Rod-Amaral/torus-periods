import TorusFiveChainGridKeep
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

theorem swept {w mask i n:ℕ} {f:ℕ→ℕ→Bool}
    (hi:w.testBit i=true) (p:mask.testBit i=true) (a:sweep f mask n w=true) :
    ∃b:ℕ,f i b=true ∧ ∀j:ℕ,w.testBit j=true→(mask.testBit j=false ∨ j< i)→b.testBit j=true:=by
  induction n generalizing w with
  | zero =>
    simp only [sweep,decide_eq_true_eq] at a
    have e:=congrArg (fun x:ℕ=>x.testBit i) a
    simp [hi,p] at e
  | succ n ih =>
    let v:=w &&& mask
    have u:v.testBit i=true:=by rw [Nat.testBit_and,hi,p];rfl
    have g:v≠0:=by intro e;rw [e] at u;simp at u
    let l:=v.log2
    have c: i≤l:=(Nat.le_log2 g).mpr (by
      by_contra! h
      rw [Nat.testBit_lt_two_pow h] at u
      contradiction)
    have t:=Nat.testBit_log2 g
    simp only [v,Nat.testBit_and,Bool.and_eq_true] at t
    let b:=w ^^^ (2^l)
    have keep {j:ℕ} (e:w.testBit j=true) (m:mask.testBit j=false ∨ j< l) : b.testBit j=true:=by
      have ne:l≠j:=by
        rintro rfl
        rcases m with m|m
        · exact Bool.false_ne_true (m.symm.trans t.2)
        omega
      simp [b,Nat.testBit_xor,e,ne]
    rw [sweep] at a
    change (if v=0 then true else f l b && sweep f mask n b)=true at a
    rw [ite_eq_right g,Bool.and_eq_true] at a
    rcases c.eq_or_lt with h|h
    · exact ⟨b,h.symm ▸ a.1,fun j e m=>keep e (by rwa [←h])⟩
    obtain ⟨x,q,r⟩:=ih (keep hi (.inr h)) a.2
    exact ⟨x,q,fun j e m=>r j (keep e (m.imp_right fun l=>l.trans h)) m⟩

#print axioms swept

end Torus.Chain
