import TorusFiveArborLevelCharge
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.firstEvery (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (n+1) z)
    (small:t+b<D) (v:Tint p (a+2) t z f) (M:Moves p (a+2) f)
    (J:First p (a+1) f) (hx:x<p^(a+2)):Needs p (a+1) t b z f (f x):=by
  obtain ⟨i,x,hi,rfl⟩:=breakdown hx
  obtain ⟨l,u,g⟩:=J.shift M
  rw [J i x hi]
  by_cases ne:f (put i 0)=f (put l 0)
  · have Q:f (put i 0)≠f (put u 0):=by rw [ne];exact g
    exact E.initial small v Q (fun h=>Q (by rw [h])) (J i) (J u)
  exact E.initial small v ne (fun h=>ne (by rw [h])) (J i) (J l)

theorem Stage.onlyTwo (E:Stage p M₀ N₀ Z₀ A h D s b (a+2) (n+2) z)
    (odd:2<p) (small:1+b<D) (v:Tint p (a+3) 1 z f) (M:Moves p (a+3) f)
    (Z:Solo (Needs p (a+2) 1 b z f) U) (Y:Majority p (a+3) f V):
    ∀ x<p^(a+3),f x=U ∨ f x=V:=by
  by_cases J:First p (a+2) f
  · intro x hx;exact .inl (Z _ (E.firstEvery small v M J hx))
  rw [frozen_iff] at J
  push Not at J
  obtain ⟨i,m⟩:=J
  have K:DecidedBy p (a+2) 1 1 (child z i):=fun _ _ _ _ dx=>Lip.sub E.good.lip i dx
  have G:=v.down E.good.lip i
  have agree (x:ℕ) (hx:x<p^(a+2)) (ne:f (put i x)≠U):
      ¬Beyond p (a+2) f i (f (put i x)):=by
    intro W
    exact ne (Z _ (Needs.up E.good v
      ((E.down i).firstEvery (t:=0) (by omega) G m (G.first K) hx) W))
  have alt:∃x<p^(a+2),f (put i x)≠U:=by
    by_contra! h
    obtain ⟨x,hx,y,hy,L⟩:=m
    exact L ((h x hx).trans (h y hy).symm)
  obtain ⟨x,hx,nx⟩:=alt
  have W:=agree x hx nx
  have e:=(Beyond.blocked odd W).unique Y
  unfold Beyond at W
  push Not at W
  intro t ht
  obtain ⟨l,t,hy,rfl⟩:=breakdown ht
  by_cases L:l=i
  · subst l
    by_cases c:f (put i t)=U
    · exact .inl c
    exact .inr ((Beyond.blocked odd (agree t hy c)).unique Y)
  exact .inr ((W l L t hy).trans e)

#print axioms Stage.onlyTwo

end Depth

end Torus.Pencil.Arbor
