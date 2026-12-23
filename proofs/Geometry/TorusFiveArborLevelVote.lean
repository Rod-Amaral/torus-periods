import TorusFiveArborLevelStage
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.initial (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (n+1) z) (small:t+b<D)
    (v:Tint p (a+2) t z f) (ne:U≠V) (li:l≠i)
    (fix:∀x<p^(a+1),f (put i x)=U) (alt:∀y<p^(a+1),f (put l y)=V):
    Needs p (a+1) t b z f U:=by
  have P:=Nat.pow_pos (prime p).pos (n:=a+1)
  refine ⟨⟨_,put_lt i P,fix _ P⟩,?_⟩
  intro K
  have G:Separated (a+1) t z i l (V.val-U.val):=by
    intro x hx y hy
    simpa only [fix x hx,alt y hy] using v _ (put_lt i hx) _ (put_lt l hy)
  have N:(((V.val:ℤ)-U.val:ℤ):F)≠0:=by
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact sub_ne_zero.mpr ne.symm
  obtain ⟨r,R,L⟩:=G.absent_nonzero E.good li N
  exact (E.down i).reject (k:=b) (by omega) (by omega) (G.initial E.good.lip) R L
    (fun j hj=>((K j hj).down E.good.lip i).fill fix)

theorem Stage.dual (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (n+1) z) (small:t+b<D)
    (v:Tint p (a+2) t z f) (M:Moves p (a+2) f) (J:First p (a+1) f):
    ∃U V:F,U≠V ∧ Needs p (a+1) t b z f U ∧ Needs p (a+1) t b z f V:=by
  obtain ⟨i,l,ne⟩:=J.shift M
  have li:l≠i:=by rintro rfl;exact ne rfl
  exact ⟨_,_,ne,E.initial small v ne li (J i) (J l),E.initial small v ne.symm li.symm (J l) (J i)⟩

theorem Stage.start (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) n z) (small:t+b<D)
    (v:Tint p (a+2) t z f) (M:Moves p (a+2) f) (J:First p (a+1) f):
    Vote p (a+2) f (Needs p (a+1) t b z f):=by
  have K:=(index_le p (show 0<a+2 by omega)).trans (E.good.index_le (by omega))
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨U,V,N,P,Q⟩:=E.dual small v M J
  exact ⟨⟨_,P⟩,fun _ e=>e.1,fun _ h=>(N ((h _ P).trans (h _ Q).symm)).elim⟩

theorem Stage.induce (odd:2<p) (reg:Orderly p M₀ N₀ Z₀) (E:Stage p M₀ N₀ Z₀ A h D s b (a+t+1) n z)
    (live:¬Quiet p (a+t+2) z) (small:t+b<D) (v:Tint p (a+t+2) t z f) (M:Moves p (a+t+2) f):
    Vote p (a+t+2) f (Needs p (a+t+1) t b z f):=by
  induction t generalizing n b z f with
  | zero=>
    have H:DecidedBy p (a+2) 1 1 z:=fun _ _ _ _ dx=>E.good.lip dx
    exact E.start small v M (v.first H)
  | succ t ih=>
    by_cases J:First p (a+t+2) f
    · exact E.start small v M J
    rw [frozen_iff] at J
    push Not at J
    have X:=(index_le p (show 0<a+t+3 by omega)).trans (E.good.index_le (by omega))
    obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' (show 2≤n by omega)
    have flat:¬Active (root p z):=by
      have pre:Prefix p (a+t+3) (t+1) z:=by
        intro x hx y hy
        rw [((v x hx y hy).of_dvd (pow_dvd_pow _ (Nat.le_succ (t+1)))).dvd_iff]
        exact dvd_mul_right _ _
      exact pre.flat
    have active:=reg E.node live flat
    let T (i:F):=Needs p (a+t+1) t (b+1) (child z i) (f ∘ put i)
    have P:Poll p (a+t+2) f T:=by
      refine ⟨J,?_,?_⟩
      · intro i R
        exact ih (E.down i) (active i) (by omega) (v.down E.good.lip i) R
      intro i A M Z B Y j C H
      exact v.same_live E.good (active j) (Nat.succ_pos _) Y H
    exact P.combine odd v E.good (fun _ x=>x.1)
      (fun _ _ pay out=>Needs.up E.good v pay out)

theorem Stage.extend (odd:2<p) (reg:Orderly p M₀ N₀ Z₀) (E:Stage p M₀ N₀ Z₀ A h D s 0 (a+t+1) n z)
    (live:¬Quiet p (a+t+2) z) (small:t<D) (P:Prefix p (a+t+2) t z):Prefix p (a+t+2) (t+1) z:=by
  by_contra v
  obtain ⟨f,H⟩:=P.tint
  obtain ⟨_,_,N⟩:=(E.induce odd reg live small H (H.moves v)).any
  exact N (fun _ e=>by omega)

#print axioms Stage.extend

end Depth

end Torus.Pencil.Arbor
