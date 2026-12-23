import TorusFiveArborOrbitRayWeighWeight
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem bound (F:Board q a b t) (big:17≤q):q*t≤2^a+(q+1)*(q^b-t):=by
  cases b with
  | zero=>
    have H:=F.scrap_bound big
    have :=Nat.mul_le_mul_right (q^0-t) (show q-1≤q+1 by omega)
    rw [scraps,Nat.div_eq_of_lt (by simp;omega),mul_zero,add_zero] at H
    omega
  | succ b=>exact bound_next F big

omit [Fact q.Prime] in
theorem necessary (Q:q.Prime) (big:17≤q) (T:3≤t)
    (L:Labels (2*q) (2^a*q^(b+1)) t):
    q*t≤2^a+(q+1)*(q^b-t):=by
  let _ : Fact q.Prime:=⟨Q⟩
  have C:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  obtain ⟨F⟩:=from_labels C T L
  exact bound F big

open Palette
variable {p:ℕ}

omit [Fact q.Prime] in
theorem must (D:SeamData q p a b) (H:exactFormula (2*q*p)=Palette.ceiling q p a b):
    q*(p+1)≤2^(a+1)+(q+1)*(q^b-(p+1)):=by
  have :=D.prime.two_le
  exact necessary D.qprime D.big (by omega) (D.selection.mp H)

omit [Fact q.Prime] in
theorem cannot (D:SeamData q p a b)
    (H:2^(a+1)+(q+1)*(q^b-(p+1))<q*(p+1)):
    exactFormula (2*q*p)=p^2*(2^(a+2)*q^(b+2)):=by
  rw [D.bounds.resolve_left (mt (must D) H.not_ge),Palette.ceiling]
  ring

omit [Fact q.Prime] in
theorem least (D:SeamData q p a b)
    (H:2^(a+1)+(q+1)*(q^b-(p+1))<q*(p+1)):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+2)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+2)*q^(b+2))∣r:=by
  rw [←cannot D H]
  exact all_widths _ D.width

end
end Torus.Duplex.Ridge.Weighted
