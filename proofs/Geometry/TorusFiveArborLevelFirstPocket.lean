import TorusFiveArborLevelPocket
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Barren.initial (E:Barren p D (A+1) (a+1) (n+1) z) (small:t+b+1=D)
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
  exact (E.down i).reject (k:=b) (by omega) (G.initial E.good.lip) R L
    (fun j hj=>((K j hj).down E.good.lip i).fill fix)

theorem Barren.dual (E:Barren p D (A+1) (a+1) (n+1) z) (small:t+b+1=D)
    (v:Tint p (a+2) t z f) (M:Moves p (a+2) f) (J:First p (a+1) f):
    ∃U V:F,U≠V ∧ Needs p (a+1) t b z f U ∧ Needs p (a+1) t b z f V:=by
  obtain ⟨i,l,ne⟩:=J.shift M
  have li:l≠i:=by rintro rfl;exact ne rfl
  exact ⟨_,_,ne,E.initial small v ne li (J i) (J l),E.initial small v ne.symm li.symm (J l) (J i)⟩

theorem Barren.start (E:Barren p D (A+1) (a+1) n z) (small:t+b+1=D)
    (v:Tint p (a+2) t z f) (M:Moves p (a+2) f) (J:First p (a+1) f):
    Vote p (a+2) f (Needs p (a+1) t b z f):=by
  have K:=(index_le p (show 0<a+2 by omega)).trans (E.good.index_le (by omega))
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨U,V,N,P,Q⟩:=E.dual small v M J
  exact ⟨⟨_,P⟩,fun _ e=>e.1,fun _ h=>(N ((h _ P).trans (h _ Q).symm)).elim⟩

theorem Barren.solidBlock (E:Barren p D (A+1) (a+1) (n+1) z)
    (small:t+b+1=D) (P:Solo (Needs p (a+1) t b z f) U) (ne:V≠U)
    (td:t<d) (db:d≤t+b) (N:r≠0) (C:Solid p (a+1) (f ∘ put i) V)
    (B:Blank p a d (child z i) (f ∘ put i) V r):False:=by
  have K:∀j<b,RoomAt p (a+1) (t+1+j) z f V:=by
    by_contra G
    have X:=Nat.pow_pos (prime p).pos (n:=a+1)
    exact ne (P V ⟨⟨put i 0,put_lt i X,C 0 X⟩,G⟩)
  have L:Prefix p (a+1) d (child z i):=
    fun x hx y hy=>B.same x hx y hy (C _ hx) (C _ hy)
  apply (E.down i).reject (k:=t+b-d) (by omega) L N
    (fun x hx=>B.clear x hx (C x hx))
  intro j hj
  rw [show d+1+j=t+1+(d-t+j) by omega]
  exact ((K _ (by omega)).down E.good.lip i).fill C

theorem Barren.merge (E:Barren p D (A+1) (a+1) (n+1) z)
    (small:t+1+b+1=D) (v:Tint p (a+2) (t+1) z f)
    (M:∃i:F,Moves p (a+1) (f ∘ put i))
    (sub:∀i:F,Moves p (a+1) (f ∘ put i) →
      Council p a t (b+1) (child z i) (f ∘ put i)):
    Council p (a+1) (t+1) b z f:=by
  let T (i:F):=Needs p a t (b+1) (child z i) (f ∘ put i)
  have P:Poll p (a+1) f T:=by
    refine ⟨M,fun i h=>(sub i h).vote,?_⟩
    intro i U m w V Y j W C
    exact (sub i m).agrees E.good v w Y C
  have lift:∀i B,T i B → Beyond p (a+1) f i B → Needs p (a+1) (t+1) b z f B:=
    fun _ _ u w=>Needs.up E.good v u w
  have R:=combineAll P v E.good (fun _ x=>x.1) lift
  refine ⟨R,?_⟩
  intro U single V Y d td db r N B
  obtain ⟨W,ne,Z⟩:=R.only U single
  have h:V≠U:=fun e=>ne ((Z.unique Y).trans e)
  obtain ⟨all,alt⟩:=coverage P v E.good lift single Y
  rcases alt with ⟨i,C⟩|⟨i,m,Q,A⟩
  · exact E.solidBlock small single h td db N C (B.down E.good.lip all i)
  exact (sub i m).guard U Q V A d (by omega) (by omega) r N (B.down E.good.lip all i)

theorem Barren.opening (E:Barren p D (A+1) (a+1) n z)
    (small:t+b+1=D) (v:Tint p (a+2) t z f) (M:Moves p (a+2) f)
    (J:First p (a+1) f):Council p (a+1) t b z f:=by
  refine ⟨E.start small v M J,?_⟩
  intro U L
  have K:=(index_le p (show 0<a+2 by omega)).trans (E.good.index_le (by omega))
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨A,B,N,P,Q⟩:=E.dual small v M J
  exact (N ((L _ P).trans (L _ Q).symm)).elim

theorem Barren.council (E:Barren p D (k+1) (a+k+1) n z)
    (small:t+b+1=D) (v:Tint p (a+k+2) t z f) (M:Moves p (a+k+2) f)
    (kt:k≤t) (det:DecidedBy p (a+k+2) (k+1) (t+1) z):
    Council p (a+k+1) t b z f:=by
  induction k generalizing t n b z f with
  | zero=>exact E.opening small v M (v.first det)
  | succ k ih=>
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    by_cases J:First p (a+k+2) f
    · exact E.opening small v M J
    rw [frozen_iff] at J
    push Not at J
    have X:=(index_le p (show 0<a+k+3 by omega)).trans (E.good.index_le (by omega))
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    exact E.merge small v J
      (fun i h=>ih (E.down i) (by omega) (v.down E.good.lip i) h
        (by omega) (det.down E.good.lip i))

theorem earlyPocket (H:Feasible p (a+k+2) n z)
    (P:Prefix p (a+k+2) t z) (v:¬Prefix p (a+k+2) (t+1) z)
    (kt:k≤t) (det:DecidedBy p (a+k+2) (k+1) (t+1) z):
    Pocket p (t+1) (k+1) (a+k+1) z:=by
  by_contra g
  have E:Barren p (t+1) (k+1) (a+k+1) n z:=⟨H,by omega,g⟩
  obtain ⟨f,K⟩:=P.tint
  obtain ⟨_,_,N⟩:=(E.council (b:=0) rfl K (K.moves v) kt det).vote.any
  exact N (fun _ x=>by omega)

/-- If the first change in the output is at j, there is a ball
    of depth j+1 that gains j+1 digits on every pair. -/
theorem firstPocket (H:Feasible p (a+t+2) n z)
    (P:Prefix p (a+t+2) t z) (v:¬Prefix p (a+t+2) (t+1) z):
    Pocket p (t+1) (t+1) (a+t+1) z:=by
  exact earlyPocket H P v (le_refl t) (fun _ _ _ _ X=>H.lip X)

#print axioms earlyPocket
#print axioms firstPocket

end Depth

end Torus.Pencil.Arbor
