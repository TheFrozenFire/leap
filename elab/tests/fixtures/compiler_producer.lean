module

@[noinline] private def compilerFixtureDependency (x : Nat) : Nat := x + 4

@[noinline] public def compilerFixtureProducer (x : Nat) : Nat := compilerFixtureDependency x * 2
