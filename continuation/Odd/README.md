# Odd sharp family

Gateway.lean proves the lower-bound prefix estimate using the height on the two paths, the count of exits from B and the shared ray invariant. Assembly.lean combines it with the first-collision, gateway and return arguments. CycleWitness.lean evaluates the alternating witness in both parity cases. Canonical.lean transfers the conclusions to the original finite DFA definitions. Its two principal declarations are finiteThreshold and finiteRecurrenceCost.
